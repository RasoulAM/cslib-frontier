/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Definitions for Plain-Model Multi-Party Unauthenticated-Network UC Impossibility

This module defines the `(In Out : Type)`-polymorphic plain-model `n`-party unauthenticated-network
protocol interface `PlainNetProtocol`, its UC wrapper `PlainNetProtocol.toProtocol` (independent
per-party initialization via `initMap`, empty initial network state, unauthenticated
`step`/`deliver` network queries, honest party outputs never overwritten, no local-I/O backdoors),
scenario bundles (`PlainNetScenario`, carrying a general final `poll : In`), sharp local-transition
budgets (`SessionStepBounded`), direct/honest/local-simulation runners, distinguishing environments
(`honestEnv`, `forgeEnv`, `mitmEnv`), and external/total call budgets.

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiPartyPlain.PlainNetProtocol`, `PlainNetQ`:
  polymorphic plain-model `n`-party unauthenticated-network protocol interface and network query
  type.
* `Cslib.Crypto.Protocols.UC.MultiPartyPlain.initMap`, `PlainNetProtocol.toProtocol`:
  independent per-party initializer and UC protocol wrapper.
* `Cslib.Crypto.Protocols.UC.MultiPartyPlain.PlainNetScenario`, `PlainNetScenario.queryBound`,
  `SessionStepBounded`: scenario bundle with arbitrary `poll : In`, external query bound, and sharp
  local-transition budget.
* `Cslib.Crypto.Protocols.UC.MultiPartyPlain.directDeliverStep`, `directSchedStep`,
  `runDirectSched`, `runDirectInputs`, `PlainNetProtocol.acceptGame`,
  `PlainNetProtocol.acceptProb`: direct execution runners, acceptance game, and acceptance
  probability.
* `Cslib.Crypto.Protocols.UC.MultiPartyPlain.runHonestSched`, `runHonestInputs`, `honestEnv`:
  passive honest-relay runners and environment at `C = empty`.
* `Cslib.Crypto.Protocols.UC.MultiPartyPlain.forgeDeliverStep`, `forgeSchedStep`,
  `runForgeSched`, `runForgeInputs`, `runForgeSession`, `forgeEnv`, `mitmEnv`: local-simulation
  session runners, single-session impersonation environment, and two-session active MITM
  environment at `C = empty`.

## Main results

* `Cslib.Crypto.Protocols.UC.MultiPartyPlain.PlainNetProtocol.toProtocol_polyBounded`:
  polynomial protocol call budget.
* `Cslib.Crypto.Protocols.UC.MultiPartyPlain.isExtQueryBounded_honestEnv`,
  `isExtQueryBounded_forgeEnv`, `isExtQueryBounded_mitmEnv`: external query budgets independent of
  `P`'s private coin counts.
* `Cslib.Crypto.Protocols.UC.MultiPartyPlain.isQueryBounded_forgeEnv`, `isQueryBounded_mitmEnv`:
  sharp total call budgets (private samples plus external queries), requiring no bounds on unused
  parties or empty schedules.
-/

namespace Cslib.Crypto.Protocols.UC.MultiPartyPlain

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

/-! ### Plain-model `n`-party unauthenticated-network protocol -/

/-- Plain-model `n`-party protocol over an unauthenticated point-to-point network matching the
`(In, Out)` party-port interface, with independent per-party initializers and no shared setup,
PKI, CRS, or authenticated channels. -/
public structure PlainNetProtocol (n : ℕ) (In Out S Msg : Type) : Type where
  /-- Independent initialization sampler for each party `i : Fin n`. -/
  init : ℕ → Fin n → ProbComp S
  /-- Party-port transition of party `i`. -/
  onInput : ℕ → Fin n → In → S → ProbComp (Option Out × S)
  /-- Outgoing network-message step of party `src` toward peer `dst`. -/
  send : ℕ → Fin n → Fin n → S → ProbComp (Option Msg × S)
  /-- Incoming network-message step of party `dst` receiving `m` from purported sender `src`. -/
  recv : ℕ → Fin n → Fin n → Msg → S → ProbComp S

/-- Unauthenticated point-to-point network queries for `PlainNetProtocol`: the adversary may pull
outgoing messages from `src` toward `dst` and deliver arbitrary messages to `dst` claiming sender
`src`. -/
public inductive PlainNetQ (n : ℕ) (Msg : Type) : Type
  | step (src dst : Fin n)
  | deliver (src dst : Fin n) (msg : Msg)
  deriving DecidableEq, Repr

/-- Sequentially sample independent local states for every party index in `ps`, storing them into
`st`. -/
@[expose] public def initMap {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) :
    List (Fin n) → (Fin n → Option S) → ProbComp (Fin n → Option S)
  | [], st => pure st
  | i :: rest, st => do
    let si ← P.init κ i
    initMap P κ rest (Function.update st i (some si))

/-- Evaluating `initMap` when every party initializes purely to `s0` replaces each `i` in `l`
with `some s0` and preserves all other entries of `st`. -/
public theorem initMap_pure_eq {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (s₀ : S) (hP : ∀ i, P.init κ i = pure s₀)
    (l : List (Fin n)) (st : Fin n → Option S) {α : Type}
    (k : (Fin n → Option S) → ProbComp α) :
    (initMap P κ l st >>= k).eval = (k (fun i => if i ∈ l then some s₀ else st i)).eval := by
  induction l generalizing st with
  | nil => simp [initMap]
  | cons j rest ih =>
    simp only [initMap, hP, pure_bind, ih]
    congr 2
    funext i
    by_cases h1 : i ∈ rest
    · simp [h1]
    · by_cases h2 : i = j
      · subst h2
        simp [h1]
      · simp [h1, h2]

/-- UC protocol wrapper for `P : PlainNetProtocol n In Out S Msg` over an unauthenticated network
with independent per-party initialization (`initMap`) and empty initial network state. Party inputs
delegate directly to `P.onInput` without overwriting honest outputs or exposing local-I/O
backdoors. -/
@[expose] public def PlainNetProtocol.toProtocol {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) :
    Protocol n In Out (PlainNetQ n Msg) (Option Msg) :=
  fun κ _ =>
    { State := Fin n → Option S
      init := initMap P κ (List.finRange n) (fun _ => none)
      handle := fun q st =>
        match q with
        | .inl (i, x) =>
          match st i with
          | none => pure (none, st)
          | some si =>
            ProbOracleComp.sample do
              let (o, si') ← P.onInput κ i x si
              pure (o, Function.update st i (some si'))
        | .inr (.step src dst) =>
          match st src with
          | none => pure (none, st)
          | some s =>
            ProbOracleComp.sample do
              let (m?, s') ← P.send κ src dst s
              pure (m?, Function.update st src (some s'))
        | .inr (.deliver src dst m) =>
          match st dst with
          | none => pure (none, st)
          | some d =>
            ProbOracleComp.sample do
              let d' ← P.recv κ dst src m d
              pure (none, Function.update st dst (some d')) }

/-! ### Protocol call budgets -/

private theorem qb_initMap {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) {tInit : ℕ} (ps : List (Fin n))
    (hInit : ∀ i ∈ ps, (P.init κ i).IsQueryBounded tInit) (st : Fin n → Option S) :
    (initMap P κ ps st).IsQueryBounded (ps.length * tInit) := by
  induction ps generalizing st with
  | nil => exact (OracleComp.IsCostBounded.pure st 0).mono (by simp)
  | cons i rest ih =>
    dsimp only [initMap, List.length_cons]
    have hrest : ∀ j ∈ rest, (P.init κ j).IsQueryBounded tInit :=
      fun j hj => hInit j (List.mem_cons_of_mem i hj)
    exact ((hInit i List.mem_cons_self).bind fun si =>
      ih hrest (Function.update st i (some si))).mono (by
        rw [Nat.add_mul, Nat.one_mul]
        omega)

private theorem qb_sample_bind_pure {ι : Type} {I : ι → Type} {α β : Type}
    {p : ProbComp α} {f : α → β} {t : ℕ} (hp : p.IsQueryBounded t) :
    OracleComp.IsQueryBounded
      (ProbOracleComp.sample (spec := I) (p >>= fun a => pure (f a))) t :=
  Machine.isQueryBounded_sample hp.bind_pure

private theorem PlainNetProtocol.toProtocol_isBounded {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (C : Finset (Fin n)) {tInit tStep : ℕ}
    (hInit : ∀ i, (P.init κ i).IsQueryBounded tInit)
    (hIn : ∀ i x s, (P.onInput κ i x s).IsQueryBounded tStep)
    (hS : ∀ src dst s, (P.send κ src dst s).IsQueryBounded tStep)
    (hR : ∀ dst src m s, (P.recv κ dst src m s).IsQueryBounded tStep) :
    (P.toProtocol κ C).IsBounded (max (n * tInit) tStep) := by
  refine ⟨?_, fun q st => ?_⟩
  · have h := qb_initMap P κ (List.finRange n) (fun i _ => hInit i) (fun _ => none)
    rw [List.length_finRange] at h
    exact h.mono (le_max_left _ _)
  · rcases q with ⟨i, x⟩ | nq
    · dsimp only [PlainNetProtocol.toProtocol, StateT.run]
      cases st i with
      | none => exact OracleComp.IsCostBounded.pure _ _
      | some si => exact (qb_sample_bind_pure (hIn i x si)).mono (le_max_right _ _)
    · cases nq with
      | step src dst =>
        dsimp only [PlainNetProtocol.toProtocol, StateT.run]
        cases st src with
        | none => exact OracleComp.IsCostBounded.pure _ _
        | some s => exact (qb_sample_bind_pure (hS src dst s)).mono (le_max_right _ _)
      | deliver src dst m =>
        dsimp only [PlainNetProtocol.toProtocol, StateT.run]
        cases st dst with
        | none => exact OracleComp.IsCostBounded.pure _ _
        | some d => exact (qb_sample_bind_pure (hR dst src m d)).mono (le_max_right _ _)

/-- Polynomial call budget for `PlainNetProtocol.toProtocol` from polynomial `ProbComp` call
budgets on the initializer and transition samplers. -/
public theorem PlainNetProtocol.toProtocol_polyBounded {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (pInit pStep : Polynomial ℕ)
    (hInit : ∀ κ i, (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hIn : ∀ κ i x s, (P.onInput κ i x s).IsQueryBounded (pStep.eval κ))
    (hS : ∀ κ src dst s, (P.send κ src dst s).IsQueryBounded (pStep.eval κ))
    (hR : ∀ κ dst src m s, (P.recv κ dst src m s).IsQueryBounded (pStep.eval κ)) :
    P.toProtocol.PolyBounded (Polynomial.C n * pInit + pStep) := fun κ C =>
  (P.toProtocol_isBounded κ C (hInit κ) (hIn κ) (hS κ) (hR κ)).mono <| by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    omega

/-! ### Scenarios, runners, and distinguishing environments -/

/-- A plain-model `n`-party execution scenario: pre-input directed relay schedule, party input
sequence, post-input directed relay schedule, target party whose final poll output is evaluated,
final poll input `poll : In`, and acceptance predicate `pred`. -/
public structure PlainNetScenario (n : ℕ) (In Out : Type) : Type where
  /-- Directed `(src, dst)` relay steps before party inputs. -/
  preSched : List (Fin n × Fin n)
  /-- Ordered `(party, input)` calls between `preSched` and `postSched`. -/
  inputs : List (Fin n × In)
  /-- Directed `(src, dst)` relay steps after party inputs. -/
  postSched : List (Fin n × Fin n)
  /-- Party whose final `poll` output is evaluated by `pred`. -/
  target : Fin n
  /-- Final input query issued to `target`. -/
  poll : In
  /-- Acceptance predicate on `target`'s `poll` output. -/
  pred : Option Out → Bool

/-- Sufficient external query bound for running a single `PlainNetScenario` session. -/
@[expose] public def PlainNetScenario.queryBound {n : ℕ} {In Out : Type}
    (sc : PlainNetScenario n In Out) : ℕ :=
  2 * sc.preSched.length + sc.inputs.length + 2 * sc.postSched.length + 1

/-- Sharp local-transition call budget for `runForgeSession P kappa active sc`: requires `tStep`
bounds only on locally simulated transitions actually reachable in `sc` (no bounds on `active`,
unused inputs, or empty schedules). -/
public structure SessionStepBounded {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active : Fin n)
    (sc : PlainNetScenario n In Out) (tStep : ℕ) : Prop where
  /-- Bound on locally simulated party inputs (`i != active`). -/
  onInput : ∀ p ∈ sc.inputs, p.1 ≠ active → ∀ s, (P.onInput κ p.1 p.2 s).IsQueryBounded tStep
  /-- Bound on a locally simulated final poll (vacuous when `sc.target = active`). -/
  onPoll : sc.target ≠ active → ∀ s, (P.onInput κ sc.target sc.poll s).IsQueryBounded tStep
  /-- Bound on locally simulated `send` steps (`src != active`, vacuous for empty schedules). -/
  send : ∀ p ∈ sc.preSched ++ sc.postSched, p.1 ≠ active → ∀ s,
    (P.send κ p.1 p.2 s).IsQueryBounded tStep
  /-- Bound on locally simulated `recv` steps (`dst != active`, vacuous for empty schedules). -/
  recv : ∀ p ∈ sc.preSched ++ sc.postSched, p.2 ≠ active → ∀ m s,
    (P.recv κ p.2 p.1 m s).IsQueryBounded tStep

/-- Construct `SessionStepBounded` from uniform bounds on `onInput`, `send`, and `recv`. -/
public theorem SessionStepBounded.of_forall {n : ℕ} {In Out S Msg : Type}
    {P : PlainNetProtocol n In Out S Msg} {κ : ℕ} {active : Fin n}
    {sc : PlainNetScenario n In Out} {tStep : ℕ}
    (hIn : ∀ i x s, (P.onInput κ i x s).IsQueryBounded tStep)
    (hS : ∀ src dst s, (P.send κ src dst s).IsQueryBounded tStep)
    (hR : ∀ dst src m s, (P.recv κ dst src m s).IsQueryBounded tStep) :
    SessionStepBounded P κ active sc tStep :=
  ⟨fun p _ _ s => hIn p.1 p.2 s, fun _ s => hIn sc.target sc.poll s,
    fun p _ _ s => hS p.1 p.2 s, fun p _ _ m s => hR p.2 p.1 m s⟩

/-- Deliver `m` from `src` to `dst` directly on local party state map `st`. -/
@[expose] public def directDeliverStep {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (src dst : Fin n) (m : Msg)
    (st : Fin n → Option S) : ProbComp (Fin n → Option S) :=
  match st dst with
  | none => pure st
  | some d => do
    let d' ← P.recv κ dst src m d
    pure (Function.update st dst (some d'))

/-- Execute a single directed relay step `(src, dst)` directly on local party state map `st`. -/
@[expose] public def directSchedStep {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (src dst : Fin n)
    (st : Fin n → Option S) : ProbComp (Fin n → Option S) :=
  match st src with
  | none => pure st
  | some s => do
    let (m?, s') ← P.send κ src dst s
    let st1 := Function.update st src (some s')
    match m? with
    | none => pure st1
    | some m => directDeliverStep P κ src dst m st1

/-- Execute a directed relay schedule directly on local party state map `st`. -/
@[expose] public def runDirectSched {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) :
    List (Fin n × Fin n) → (Fin n → Option S) → ProbComp (Fin n → Option S)
  | [], st => pure st
  | (src, dst) :: rest, st => directSchedStep P κ src dst st >>= runDirectSched P κ rest

/-- Execute a sequence of party inputs directly on local party state map `st`. -/
@[expose] public def runDirectInputs {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) :
    List (Fin n × In) → (Fin n → Option S) → ProbComp (Fin n → Option S)
  | [], st => pure st
  | (i, x) :: rest, st =>
    match st i with
    | none => runDirectInputs P κ rest st
    | some si => do
      let (_, si') ← P.onInput κ i x si
      runDirectInputs P κ rest (Function.update st i (some si'))

/-- Direct honest execution game of `P` on scenario `sc`: independently initialize all parties,
run `sc.preSched`, deliver `sc.inputs`, run `sc.postSched`, poll `sc.target` with `sc.poll`, and
evaluate `sc.pred`. -/
@[expose] public noncomputable def PlainNetProtocol.acceptGame {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (sc : PlainNetScenario n In Out) : Game :=
  ProbComp.eval do
    let st ← initMap P κ (List.finRange n) (fun _ => none)
    let st ← runDirectSched P κ sc.preSched st
    let st ← runDirectInputs P κ sc.inputs st
    let st ← runDirectSched P κ sc.postSched st
    match st sc.target with
    | none => pure (sc.pred none)
    | some s => do
      let (out, _) ← P.onInput κ sc.target sc.poll s
      pure (sc.pred out)

/-- Acceptance probability of an honest execution of `P` on scenario `sc`. -/
@[expose] public noncomputable def PlainNetProtocol.acceptProb {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (sc : PlainNetScenario n In Out) : ℝ≥0 :=
  Game.succProbability (P.acceptGame κ sc)

/-- Passively relay `sched` between honest parties through the dummy adversary. -/
@[expose] public def runHonestSched {n : ℕ} {In Out : Type} (Msg : Type) :
    List (Fin n × Fin n) →
      ProbOracleComp (execSpec n In Out
        (RoutedNetQ n In (PlainNetQ n Msg))
        (RoutedNetR Out (Option Msg))) Unit
  | [] => pure ()
  | (src, dst) :: rest => do
    let r ← queryAdv (.inr (.step src dst))
    match r with
    | .inr (some m) =>
      let _ ← queryAdv (.inr (.deliver src dst m))
      runHonestSched Msg rest
    | _ => runHonestSched Msg rest

/-- Deliver `ops` directly to the corresponding honest parties. -/
@[expose] public def runHonestInputs {n : ℕ} {In Out : Type} (Msg : Type) :
    List (Fin n × In) →
      ProbOracleComp (execSpec n In Out
        (RoutedNetQ n In (PlainNetQ n Msg))
        (RoutedNetR Out (Option Msg))) Unit
  | [] => pure ()
  | (i, x) :: rest => do
    let _ ← queryParty i x
    runHonestInputs Msg rest

/-- Honest passive-relay environment at `C = empty` executing scenario `sc kappa`. -/
@[expose] public def honestEnv {n : ℕ} {In Out : Type} (Msg : Type)
    (sc : ℕ → PlainNetScenario n In Out) :
    Environment n In Out
      (RoutedNetQ n In (PlainNetQ n Msg))
      (RoutedNetR Out (Option Msg)) :=
  fun κ _ => do
    runHonestSched Msg (sc κ).preSched
    runHonestInputs Msg (sc κ).inputs
    runHonestSched Msg (sc κ).postSched
    let out ← queryParty (sc κ).target (sc κ).poll
    pure ((sc κ).pred out)

/-- Deliver `m` from `src` to `dst` in local-simulation mode (`active` routed via protocol oracle,
all other parties simulated locally in `loc`). -/
@[expose] public def forgeDeliverStep {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active src dst : Fin n) (m : Msg)
    (loc : Fin n → Option S) :
    ProbOracleComp (execSpec n In Out
      (RoutedNetQ n In (PlainNetQ n Msg))
      (RoutedNetR Out (Option Msg))) (Fin n → Option S) :=
  if dst = active then do
    let _ ← queryAdv (.inr (.deliver src active m))
    pure loc
  else
    match loc dst with
    | none => pure loc
    | some d => do
      let d' ← ProbOracleComp.sample (P.recv κ dst src m d)
      pure (Function.update loc dst (some d'))

/-- Replay a single directed relay step `(src, dst)` with only party `active` routed through the
protocol oracle and all other parties `p != active` simulated locally in `loc`. -/
@[expose] public def forgeSchedStep {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active src dst : Fin n)
    (loc : Fin n → Option S) :
    ProbOracleComp (execSpec n In Out
      (RoutedNetQ n In (PlainNetQ n Msg))
      (RoutedNetR Out (Option Msg))) (Fin n → Option S) :=
  if src = active then do
    let r ← queryAdv (.inr (.step active dst))
    match r with
    | .inr (some m) => forgeDeliverStep P κ active active dst m loc
    | _ => pure loc
  else
    match loc src with
    | none => pure loc
    | some s => do
      let (m?, s') ← ProbOracleComp.sample (P.send κ src dst s)
      let loc1 := Function.update loc src (some s')
      match m? with
      | none => pure loc1
      | some m => forgeDeliverStep P κ active src dst m loc1

/-- Replay `sched` with only party `active` routed through the protocol oracle and all other
parties `p != active` simulated locally in `loc`. -/
@[expose] public def runForgeSched {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active : Fin n) :
    List (Fin n × Fin n) → (Fin n → Option S) →
      ProbOracleComp (execSpec n In Out
        (RoutedNetQ n In (PlainNetQ n Msg))
        (RoutedNetR Out (Option Msg))) (Fin n → Option S)
  | [], loc => pure loc
  | (src, dst) :: rest, loc =>
    forgeSchedStep P κ active src dst loc >>= runForgeSched P κ active rest

/-- Replay `ops` with only party `active` queried via `queryParty` and all other parties simulated
locally in `loc`. -/
@[expose] public def runForgeInputs {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active : Fin n) :
    List (Fin n × In) → (Fin n → Option S) →
      ProbOracleComp (execSpec n In Out
        (RoutedNetQ n In (PlainNetQ n Msg))
        (RoutedNetR Out (Option Msg))) (Fin n → Option S)
  | [], loc => pure loc
  | (i, x) :: rest, loc =>
    if i = active then do
      let _ ← queryParty active x
      runForgeInputs P κ active rest loc
    else
      match loc i with
      | none => runForgeInputs P κ active rest loc
      | some si => do
        let (_, si') ← ProbOracleComp.sample (P.onInput κ i x si)
        runForgeInputs P κ active rest (Function.update loc i (some si'))

/-- Run a complete single-active-party session for scenario `sc`: sample local states for all
`p != active`, replay `preSched`, `inputs`, and `postSched`, poll `sc.target` with `sc.poll` (via
`queryParty` if `sc.target = active`, otherwise locally), and evaluate `sc.pred`. -/
@[expose] public def runForgeSession {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active : Fin n)
    (sc : PlainNetScenario n In Out) :
      ProbOracleComp (execSpec n In Out
        (RoutedNetQ n In (PlainNetQ n Msg))
        (RoutedNetR Out (Option Msg))) Bool := do
  let loc ← ProbOracleComp.sample (initMap P κ ((List.finRange n).erase active) (fun _ => none))
  let loc ← runForgeSched P κ active sc.preSched loc
  let loc ← runForgeInputs P κ active sc.inputs loc
  let loc ← runForgeSched P κ active sc.postSched loc
  if sc.target = active then do
    let out ← queryParty active sc.poll
    pure (sc.pred out)
  else
    match loc sc.target with
    | none => pure (sc.pred none)
    | some s => do
      let (out, _) ← ProbOracleComp.sample (P.onInput κ sc.target sc.poll s)
      pure (sc.pred out)

/-- Active impersonation environment at `C = empty`: keeps only `(sc kappa).target` active in the
real execution and simulates every other party locally (never activating any peer). -/
@[expose] public def forgeEnv {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (sc : ℕ → PlainNetScenario n In Out) :
    Environment n In Out
      (RoutedNetQ n In (PlainNetQ n Msg))
      (RoutedNetR Out (Option Msg)) :=
  fun κ _ => runForgeSession P κ (sc κ).target (sc κ)

/-- Two-session active MITM environment at `C = empty`: runs Session A with only `owner` active on
`scA kappa`, runs Session B with only `target` active on `scB kappa`, and outputs `okA && okB`.
When `owner != target`, the two honest parties are disjoint. -/
@[expose] public def mitmEnv {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (owner target : Fin n)
    (scA scB : ℕ → PlainNetScenario n In Out) :
    Environment n In Out
      (RoutedNetQ n In (PlainNetQ n Msg))
      (RoutedNetR Out (Option Msg)) :=
  fun κ _ => do
    let okA ← runForgeSession P κ owner (scA κ)
    let okB ← runForgeSession P κ target (scB κ)
    pure (okA && okB)

/-! ### External and sharp total query budgets -/

private theorem extQB_runHonestSched {n : ℕ} {In Out : Type} (Msg : Type)
    (sched : List (Fin n × Fin n)) :
    ProbOracleComp.IsQueryBounded (runHonestSched (In := In) (Out := Out) Msg sched)
      (2 * sched.length) := by
  induction sched with
  | nil => exact OracleComp.IsCostBounded.pure () 0
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    dsimp only [runHonestSched, List.length_cons]
    refine (ProbOracleComp.isCostBounded_query_bind (n := 2 * rest.length + 1) ?_).mono (by omega)
    rintro (_ | (_ | m))
    · exact ih.mono (by omega)
    · exact ih.mono (by omega)
    · exact ProbOracleComp.isCostBounded_query_bind (n := 2 * rest.length) (fun _ => ih)

private theorem extQB_runHonestInputs {n : ℕ} {In Out : Type} (Msg : Type)
    (ops : List (Fin n × In)) :
    ProbOracleComp.IsQueryBounded (runHonestInputs (Out := Out) Msg ops) ops.length := by
  induction ops with
  | nil => exact OracleComp.IsCostBounded.pure () 0
  | cons p rest ih =>
    rcases p with ⟨i, x⟩
    dsimp only [runHonestInputs, List.length_cons]
    exact ProbOracleComp.isCostBounded_query_bind (n := rest.length) fun _ => ih

/-- External query budget `(sc kappa).queryBound` for `honestEnv`. -/
public theorem isExtQueryBounded_honestEnv {n : ℕ} {In Out : Type} (Msg : Type)
    (sc : ℕ → PlainNetScenario n In Out) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (honestEnv Msg sc κ z) (sc κ).queryBound := by
  dsimp only [honestEnv, PlainNetScenario.queryBound]
  refine ((extQB_runHonestSched Msg (sc κ).preSched).bind fun _ =>
    (extQB_runHonestInputs Msg (sc κ).inputs).bind fun _ =>
      (extQB_runHonestSched Msg (sc κ).postSched).bind fun _ =>
        ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private theorem qb_queryAdv {n : ℕ} {In Out Msg : Type}
    (q : RoutedNetQ n In (PlainNetQ n Msg)) :
    OracleComp.IsQueryBounded (queryAdv (n := n) (In := In) (Out := Out)
      (AdvQ := RoutedNetQ n In (PlainNetQ n Msg))
      (AdvR := RoutedNetR Out (Option Msg)) q) 1 :=
  OracleComp.IsCostBounded.query _

private theorem qb_queryParty {n : ℕ} {In Out Msg : Type} (i : Fin n) (x : In) :
    OracleComp.IsQueryBounded (queryParty (n := n) (In := In) (Out := Out)
      (AdvQ := RoutedNetQ n In (PlainNetQ n Msg))
      (AdvR := RoutedNetR Out (Option Msg)) i x) 1 :=
  OracleComp.IsCostBounded.query _

private theorem extQB_forgeDeliverStep {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active src dst : Fin n) (m : Msg)
    (loc : Fin n → Option S) :
    ProbOracleComp.IsQueryBounded (forgeDeliverStep P κ active src dst m loc) 1 := by
  dsimp only [forgeDeliverStep]
  by_cases hd : dst = active
  · simp only [hd, ↓reduceIte]
    exact ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
      OracleComp.IsCostBounded.pure _ 0
  · simp only [hd, ↓reduceIte]
    cases loc dst with
    | none => exact OracleComp.IsCostBounded.pure _ 1
    | some _ =>
      exact (ProbOracleComp.isCostBounded_sample_bind (n := 0) fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)

private theorem extQB_forgeSchedStep {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active src dst : Fin n)
    (loc : Fin n → Option S) :
    ProbOracleComp.IsQueryBounded (forgeSchedStep P κ active src dst loc) 2 := by
  dsimp only [forgeSchedStep]
  by_cases hs : src = active
  · simp only [hs, ↓reduceIte]
    refine ProbOracleComp.isCostBounded_query_bind (n := 1) fun r => ?_
    rcases r with _ | (_ | m)
    · exact OracleComp.IsCostBounded.pure _ 1
    · exact OracleComp.IsCostBounded.pure _ 1
    · exact extQB_forgeDeliverStep P κ active active dst m loc
  · simp only [hs, ↓reduceIte]
    cases loc src with
    | none => exact OracleComp.IsCostBounded.pure _ 2
    | some _ =>
      refine (ProbOracleComp.isCostBounded_sample_bind (n := 1) fun ⟨m?, s'⟩ => ?_).mono (by omega)
      cases m? with
      | none => exact OracleComp.IsCostBounded.pure _ 1
      | some m => exact extQB_forgeDeliverStep P κ active src dst m _

private theorem extQB_runForgeSched {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active : Fin n)
    (sched : List (Fin n × Fin n)) (loc : Fin n → Option S) :
    ProbOracleComp.IsQueryBounded (runForgeSched P κ active sched loc) (2 * sched.length) := by
  induction sched generalizing loc with
  | nil => exact OracleComp.IsCostBounded.pure loc 0
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    exact ((extQB_forgeSchedStep P κ active src dst loc).bind ih).mono (by
      simp only [List.length_cons]
      omega)

private theorem extQB_runForgeInputs {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active : Fin n)
    (ops : List (Fin n × In)) (loc : Fin n → Option S) :
    ProbOracleComp.IsQueryBounded (runForgeInputs P κ active ops loc) ops.length := by
  induction ops generalizing loc with
  | nil => exact OracleComp.IsCostBounded.pure loc 0
  | cons p rest ih =>
    rcases p with ⟨i, x⟩
    dsimp only [runForgeInputs, List.length_cons]
    by_cases hi : i = active
    · simp only [hi, ↓reduceIte]
      exact ProbOracleComp.isCostBounded_query_bind (n := rest.length) fun _ => ih loc
    · simp only [hi, ↓reduceIte]
      cases loc i with
      | none => exact (ih loc).mono (by omega)
      | some _ =>
        exact (ProbOracleComp.isCostBounded_sample_bind fun ⟨_, _⟩ => ih _).mono (by omega)

private theorem extQB_runForgeSession {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active : Fin n)
    (sc : PlainNetScenario n In Out) :
    ProbOracleComp.IsQueryBounded (runForgeSession P κ active sc) sc.queryBound := by
  dsimp only [runForgeSession, PlainNetScenario.queryBound]
  refine ProbOracleComp.isCostBounded_sample_bind fun loc =>
    ((extQB_runForgeSched P κ active sc.preSched loc).bind fun loc1 =>
      (extQB_runForgeInputs P κ active sc.inputs loc1).bind fun loc2 =>
        (extQB_runForgeSched P κ active sc.postSched loc2).bind (m := 1) fun loc3 => ?_).mono
      (by omega)
  by_cases ht : sc.target = active
  · simp only [ht, ↓reduceIte]
    exact ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
      OracleComp.IsCostBounded.pure _ 0
  · simp only [ht, ↓reduceIte]
    cases loc3 sc.target with
    | none => exact OracleComp.IsCostBounded.pure _ 1
    | some _ =>
      exact (ProbOracleComp.isCostBounded_sample_bind (n := 0) fun ⟨_, _⟩ =>
        OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)

/-- External query budget `(sc kappa).queryBound` for `forgeEnv` (independent of `P`'s internal
coin counts). -/
public theorem isExtQueryBounded_forgeEnv {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (sc : ℕ → PlainNetScenario n In Out)
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (forgeEnv P sc κ z) (sc κ).queryBound :=
  extQB_runForgeSession P κ (sc κ).target (sc κ)

/-- External query budget `(scA kappa).queryBound + (scB kappa).queryBound` for `mitmEnv`
(independent of `P`'s internal coin counts). -/
public theorem isExtQueryBounded_mitmEnv {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (owner target : Fin n)
    (scA scB : ℕ → PlainNetScenario n In Out) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (mitmEnv P owner target scA scB κ z)
      ((scA κ).queryBound + (scB κ).queryBound) :=
  (extQB_runForgeSession P κ owner (scA κ)).bind fun _ =>
    (extQB_runForgeSession P κ target (scB κ)).bind_pure

private theorem totalQB_forgeDeliverStep {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active src dst : Fin n) (m : Msg)
    {tStep : ℕ} (hR : dst ≠ active → ∀ s, (P.recv κ dst src m s).IsQueryBounded tStep)
    (loc : Fin n → Option S) :
    OracleComp.IsQueryBounded (forgeDeliverStep P κ active src dst m loc) (tStep + 1) := by
  dsimp only [forgeDeliverStep]
  by_cases hd : dst = active
  · simp only [hd, ↓reduceIte]
    exact (qb_queryAdv (.inr (.deliver src active m))).bind_pure.mono (by omega)
  · simp only [hd, ↓reduceIte]
    cases loc dst with
    | none => exact OracleComp.IsCostBounded.pure _ _
    | some d =>
      exact (Machine.isQueryBounded_sample (hR hd d)).bind_pure.mono (Nat.le_succ _)

private theorem totalQB_forgeSchedStep {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active src dst : Fin n) {tStep : ℕ}
    (hS : src ≠ active → ∀ s, (P.send κ src dst s).IsQueryBounded tStep)
    (hR : dst ≠ active → ∀ m s, (P.recv κ dst src m s).IsQueryBounded tStep)
    (loc : Fin n → Option S) :
    OracleComp.IsQueryBounded (forgeSchedStep P κ active src dst loc) (2 * (tStep + 1)) := by
  dsimp only [forgeSchedStep]
  by_cases hs : src = active
  · simp only [hs, ↓reduceIte]
    refine ((qb_queryAdv (.inr (.step active dst))).bind (m := tStep + 1) fun r => ?_).mono
      (by omega)
    rcases r with _ | (_ | m)
    · exact OracleComp.IsCostBounded.pure _ _
    · exact OracleComp.IsCostBounded.pure _ _
    · exact totalQB_forgeDeliverStep P κ active active dst m (fun hd => hs ▸ hR hd m) loc
  · simp only [hs, ↓reduceIte]
    cases loc src with
    | none => exact OracleComp.IsCostBounded.pure _ _
    | some s =>
      refine ((Machine.isQueryBounded_sample (hS hs s)).bind (m := tStep + 1)
        fun ⟨m?, s'⟩ => ?_).mono (by omega)
      cases m? with
      | none => exact OracleComp.IsCostBounded.pure _ _
      | some m => exact totalQB_forgeDeliverStep P κ active src dst m (fun hd => hR hd m) _

private theorem totalQB_runForgeSched {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active : Fin n) {tStep : ℕ}
    (sched : List (Fin n × Fin n))
    (hS : ∀ p ∈ sched, p.1 ≠ active → ∀ s, (P.send κ p.1 p.2 s).IsQueryBounded tStep)
    (hR : ∀ p ∈ sched, p.2 ≠ active → ∀ m s, (P.recv κ p.2 p.1 m s).IsQueryBounded tStep)
    (loc : Fin n → Option S) :
    OracleComp.IsQueryBounded (runForgeSched P κ active sched loc)
      (2 * sched.length * (tStep + 1)) := by
  induction sched generalizing loc with
  | nil => exact (OracleComp.IsCostBounded.pure loc 0).mono (by simp)
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    refine ((totalQB_forgeSchedStep P κ active src dst
      (hS (src, dst) List.mem_cons_self) (hR (src, dst) List.mem_cons_self) loc).bind
      fun loc1 => ih (fun q hq => hS q (List.mem_cons_of_mem _ hq))
        (fun q hq => hR q (List.mem_cons_of_mem _ hq)) loc1).mono ?_
    simp only [List.length_cons]
    have hmul : 2 * (rest.length + 1) * (tStep + 1) =
        2 * (tStep + 1) + 2 * rest.length * (tStep + 1) := by ring
    omega

private theorem totalQB_runForgeInputs {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active : Fin n) {tStep : ℕ}
    (ops : List (Fin n × In))
    (hIn : ∀ p ∈ ops, p.1 ≠ active → ∀ s, (P.onInput κ p.1 p.2 s).IsQueryBounded tStep)
    (loc : Fin n → Option S) :
    OracleComp.IsQueryBounded (runForgeInputs P κ active ops loc)
      (ops.length * (tStep + 1)) := by
  induction ops generalizing loc with
  | nil => exact (OracleComp.IsCostBounded.pure loc 0).mono (by simp)
  | cons p rest ih =>
    rcases p with ⟨i, x⟩
    dsimp only [runForgeInputs, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    have hrest : ∀ q ∈ rest, q.1 ≠ active → ∀ s, (P.onInput κ q.1 q.2 s).IsQueryBounded tStep :=
      fun q hq => hIn q (List.mem_cons_of_mem _ hq)
    by_cases hi : i = active
    · simp only [hi, ↓reduceIte]
      exact ((qb_queryParty active x).bind fun _ => ih hrest loc).mono (by omega)
    · simp only [hi, ↓reduceIte]
      cases loc i with
      | none => exact (ih hrest loc).mono (by omega)
      | some si =>
        exact ((Machine.isQueryBounded_sample (hIn (i, x) List.mem_cons_self hi si)).bind
          fun ⟨_, _⟩ => ih hrest _).mono (by omega)

private theorem totalQB_runForgeSession {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (κ : ℕ) (active : Fin n)
    (sc : PlainNetScenario n In Out) {tInit tStep : ℕ}
    (hInit : ∀ i, i ≠ active → (P.init κ i).IsQueryBounded tInit)
    (hStep : SessionStepBounded P κ active sc tStep) :
    OracleComp.IsQueryBounded (runForgeSession P κ active sc)
      ((n - 1) * tInit + sc.queryBound * (tStep + 1)) := by
  dsimp only [runForgeSession, PlainNetScenario.queryBound]
  have hlen : ((List.finRange n).erase active).length = n - 1 := by
    rw [List.length_erase_of_mem (List.mem_finRange active), List.length_finRange]
  have hinit := Machine.isQueryBounded_sample
    (I := execSpec n In Out (RoutedNetQ n In (PlainNetQ n Msg)) (RoutedNetR Out (Option Msg)))
    (qb_initMap P κ ((List.finRange n).erase active) (fun i hi => hInit i fun heq =>
      (List.nodup_finRange n).not_mem_erase (heq ▸ hi)) (fun _ => none))
  refine (hinit.bind fun loc =>
    (totalQB_runForgeSched P κ active sc.preSched
      (fun p hp => hStep.send p (List.mem_append_left _ hp))
      (fun p hp => hStep.recv p (List.mem_append_left _ hp)) loc).bind fun loc1 =>
      (totalQB_runForgeInputs P κ active sc.inputs hStep.onInput loc1).bind fun loc2 =>
        (totalQB_runForgeSched P κ active sc.postSched
          (fun p hp => hStep.send p (List.mem_append_right _ hp))
          (fun p hp => hStep.recv p (List.mem_append_right _ hp)) loc2).bind (m := tStep + 1)
          fun loc3 => ?_).mono ?_
  · by_cases ht : sc.target = active
    · simp only [ht, ↓reduceIte]
      exact (qb_queryParty (Out := Out) (Msg := Msg) active sc.poll).bind_pure.mono
        (Nat.le_add_left 1 tStep)
    · simp only [ht, ↓reduceIte]
      cases loc3 sc.target with
      | none => exact OracleComp.IsCostBounded.pure _ _
      | some s =>
        exact (Machine.isQueryBounded_sample (hStep.onPoll ht s)).bind_pure.mono (Nat.le_succ tStep)
  · rw [hlen]
    have hsum : (2 * sc.preSched.length + sc.inputs.length + 2 * sc.postSched.length + 1) *
        (tStep + 1) =
      2 * sc.preSched.length * (tStep + 1) + sc.inputs.length * (tStep + 1) +
        2 * sc.postSched.length * (tStep + 1) + (tStep + 1) := by ring
    omega

/-- Sharp total call budget (private samples plus external queries) for `forgeEnv`, requiring no
bounds on `(sc kappa).target` or on empty schedules. -/
public theorem isQueryBounded_forgeEnv {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (sc : ℕ → PlainNetScenario n In Out)
    (κ : ℕ) (z : List Bool) {tInit tStep : ℕ}
    (hInit : ∀ i, i ≠ (sc κ).target → (P.init κ i).IsQueryBounded tInit)
    (hStep : SessionStepBounded P κ (sc κ).target (sc κ) tStep) :
    OracleComp.IsQueryBounded (forgeEnv P sc κ z)
      ((n - 1) * tInit + (sc κ).queryBound * (tStep + 1)) :=
  totalQB_runForgeSession P κ (sc κ).target (sc κ) hInit hStep

/-- Sharp total call budget (private samples plus external queries) for `mitmEnv`. -/
public theorem isQueryBounded_mitmEnv {n : ℕ} {In Out S Msg : Type}
    (P : PlainNetProtocol n In Out S Msg) (owner target : Fin n)
    (scA scB : ℕ → PlainNetScenario n In Out) (κ : ℕ) (z : List Bool) {tInit tStep : ℕ}
    (hInitA : ∀ i, i ≠ owner → (P.init κ i).IsQueryBounded tInit)
    (hInitB : ∀ i, i ≠ target → (P.init κ i).IsQueryBounded tInit)
    (hStepA : SessionStepBounded P κ owner (scA κ) tStep)
    (hStepB : SessionStepBounded P κ target (scB κ) tStep) :
    OracleComp.IsQueryBounded (mitmEnv P owner target scA scB κ z)
      (2 * ((n - 1) * tInit) + ((scA κ).queryBound + (scB κ).queryBound) * (tStep + 1)) :=
  ((totalQB_runForgeSession P κ owner (scA κ) hInitA hStepA).bind fun _ =>
    (totalQB_runForgeSession P κ target (scB κ) hInitB hStepB).bind_pure).mono (by
      rw [Nat.add_mul]
      omega)

end Cslib.Crypto.Protocols.UC.MultiPartyPlain
