/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.SyncNet
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Definitions for Plain-Model Unauthenticated-Network `fSyncNet` Impossibility

This module defines the plain-model `n`-party unauthenticated-network protocol interface
`PlainSyncNetProtocol`, its UC wrapper `PlainSyncNetProtocol.toProtocol` (independent per-party
initialization via `initMap`, empty initial network state, unauthenticated `step`/`deliver` network
queries, honest party outputs never overwritten, no local-I/O backdoors), scenario bundles
(`SyncNetScenario`), delivery/PKI predicates (`hasDeliveredPkt`, `hasRegisteredKey`), schedule and
input runners, distinguishing environments (`honestEnv`, `forgeEnv`, `mitmEnv`), and call/query
budgets supporting `CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncNet`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.PlainSyncNetProtocol`, `PlainSyncNetNetQ`:
  plain-model `n`-party unauthenticated-network protocol interface and network query type.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.initMap`,
  `PlainSyncNetProtocol.toProtocol`: independent per-party initializer and UC protocol wrapper.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.hasDeliveredPkt`, `hasRegisteredKey`:
  inbox delivery and public-key registration acceptance predicates on `Option (SyncNetOut n W)`.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.SyncNetScenario`,
  `SyncNetScenario.queryBound`: pre-input relay schedule, party input sequence, post-input relay
  schedule, target party, acceptance predicate, and external query bound.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.runDirectSched`, `runDirectInputs`,
  `PlainSyncNetProtocol.acceptGame`, `PlainSyncNetProtocol.acceptProb`: direct execution runners,
  acceptance game, and acceptance probability.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.runHonestSched`, `runHonestInputs`, `honestEnv`:
  passive honest-relay runners and environment at `C = empty`.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.runForgeSched`, `runForgeInputs`,
  `runForgeSession`, `forgeEnv`, `mitmEnv`: local-simulation session runners, single-session
  impersonation environment, and two-session active MITM environment at `C = empty`.

## Main results

* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.PlainSyncNetProtocol.toProtocol_polyBounded`:
  polynomial protocol call budget.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.isExtQueryBounded_honestEnv`,
  `isExtQueryBounded_forgeEnv`, `isExtQueryBounded_mitmEnv`: external query budgets independent of
  `P`'s private coin counts.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.isQueryBounded_forgeEnv`,
  `isQueryBounded_mitmEnv`: total call budgets (private samples plus external queries).
-/

namespace Cslib.Crypto.Protocols.UC.SyncNetImpossibility

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

/-! ### Plain-model `n`-party unauthenticated-network protocol -/

/-- Plain-model `n`-party protocol over an unauthenticated point-to-point network matching the
`(SyncNetIn W, SyncNetOut n W)` party-port interface, with independent per-party initializers and
no shared setup, PKI, CRS, or synchronous barrier. -/
public structure PlainSyncNetProtocol (n : ℕ) (W S Msg : Type) : Type where
  /-- Independent initialization sampler for each party `i : Fin n`. -/
  init : ℕ → Fin n → ProbComp S
  /-- Party-port transition of party `i`. -/
  onInput : ℕ → Fin n → SyncNetIn W → S → ProbComp (Option (SyncNetOut n W) × S)
  /-- Outgoing network-message step of party `src` toward peer `dst`. -/
  send : ℕ → Fin n → Fin n → S → ProbComp (Option Msg × S)
  /-- Incoming network-message step of party `dst` receiving `m` from purported sender `src`. -/
  recv : ℕ → Fin n → Fin n → Msg → S → ProbComp S

/-- Unauthenticated point-to-point network queries for `PlainSyncNetProtocol`: the adversary may
pull outgoing messages from `src` toward `dst` and deliver arbitrary messages to `dst` claiming
sender `src`. -/
public inductive PlainSyncNetNetQ (n : ℕ) (Msg : Type) : Type
  | step (src dst : Fin n)
  | deliver (src dst : Fin n) (msg : Msg)
  deriving DecidableEq, Repr

/-- Sequentially sample independent local states for every party index in `ps`, storing them into
`st`. -/
@[expose] public def initMap {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) :
    List (Fin n) → (Fin n → Option S) → ProbComp (Fin n → Option S)
  | [], st => pure st
  | i :: rest, st => do
    let si ← P.init κ i
    initMap P κ rest (Function.update st i (some si))

/-- Evaluating `initMap` when every party initializes purely to `s0` replaces each `i` in `l`
with `some s0` and preserves all other entries of `st`. -/
public theorem initMap_pure_eq {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (κ : ℕ) (s₀ : S) (hP : ∀ i, P.init κ i = pure s₀) (l : List (Fin n)) (st : Fin n → Option S)
    {α : Type} (k : (Fin n → Option S) → ProbComp α) :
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

/-- UC protocol wrapper for `P : PlainSyncNetProtocol n W S Msg` over an unauthenticated network
with independent per-party initialization (`initMap`) and empty initial network state. Party inputs
delegate directly to `P.onInput` without overwriting honest outputs or exposing local-I/O
backdoors. -/
@[expose] public def PlainSyncNetProtocol.toProtocol {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) :
    Protocol n (SyncNetIn W) (SyncNetOut n W) (PlainSyncNetNetQ n Msg) (Option Msg) :=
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

private theorem qb_initMap {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ)
    {tInit : ℕ} (hInit : ∀ i, (P.init κ i).IsQueryBounded tInit)
    (ps : List (Fin n)) (st : Fin n → Option S) :
    (initMap P κ ps st).IsQueryBounded (ps.length * tInit) := by
  induction ps generalizing st with
  | nil => exact (OracleComp.IsCostBounded.pure st 0).mono (by simp)
  | cons i rest ih =>
    dsimp only [initMap, List.length_cons]
    exact ((hInit i).bind fun si => ih (Function.update st i (some si))).mono (by
      rw [Nat.add_mul, Nat.one_mul]
      omega)

private theorem qb_sample_bind_pure {ι : Type} {I : ι → Type} {α β : Type}
    {p : ProbComp α} {f : α → β} {t : ℕ} (hp : p.IsQueryBounded t) :
    OracleComp.IsQueryBounded
      (ProbOracleComp.sample (spec := I) (p >>= fun a => pure (f a))) t :=
  Machine.isQueryBounded_sample (hp.bind_pure)

/-- Per-activation call budget for `PlainSyncNetProtocol.toProtocol` from pointwise `ProbComp`
call budgets on the initializer and transition samplers. -/
private theorem PlainSyncNetProtocol.toProtocol_isBounded {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (C : Finset (Fin n)) {tInit tStep : ℕ}
    (hInit : ∀ i, (P.init κ i).IsQueryBounded tInit)
    (hIn : ∀ i x s, (P.onInput κ i x s).IsQueryBounded tStep)
    (hS : ∀ src dst s, (P.send κ src dst s).IsQueryBounded tStep)
    (hR : ∀ dst src m s, (P.recv κ dst src m s).IsQueryBounded tStep) :
    (P.toProtocol κ C).IsBounded (max (n * tInit) tStep) := by
  refine ⟨?_, fun q st => ?_⟩
  · have h := qb_initMap P κ hInit (List.finRange n) (fun _ => none)
    rw [List.length_finRange] at h
    exact h.mono (le_max_left _ _)
  · rcases q with ⟨i, x⟩ | nq
    · dsimp only [PlainSyncNetProtocol.toProtocol, StateT.run]
      cases st i with
      | none => exact OracleComp.IsCostBounded.pure _ _
      | some si => exact (qb_sample_bind_pure (hIn i x si)).mono (le_max_right _ _)
    · cases nq with
      | step src dst =>
        dsimp only [PlainSyncNetProtocol.toProtocol, StateT.run]
        cases st src with
        | none => exact OracleComp.IsCostBounded.pure _ _
        | some s => exact (qb_sample_bind_pure (hS src dst s)).mono (le_max_right _ _)
      | deliver src dst m =>
        dsimp only [PlainSyncNetProtocol.toProtocol, StateT.run]
        cases st dst with
        | none => exact OracleComp.IsCostBounded.pure _ _
        | some d => exact (qb_sample_bind_pure (hR dst src m d)).mono (le_max_right _ _)

/-- Polynomial call budget for `PlainSyncNetProtocol.toProtocol` from polynomial `ProbComp` call
budgets on the initializer and transition samplers. -/
public theorem PlainSyncNetProtocol.toProtocol_polyBounded {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (pInit pStep : Polynomial ℕ)
    (hInit : ∀ κ i, (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hIn : ∀ κ i x s, (P.onInput κ i x s).IsQueryBounded (pStep.eval κ))
    (hS : ∀ κ src dst s, (P.send κ src dst s).IsQueryBounded (pStep.eval κ))
    (hR : ∀ κ dst src m s, (P.recv κ dst src m s).IsQueryBounded (pStep.eval κ)) :
    P.toProtocol.PolyBounded (Polynomial.C n * pInit + pStep) := fun κ C =>
  (P.toProtocol_isBounded κ C (hInit κ) (hIn κ) (hS κ) (hR κ)).mono <| by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    omega

/-! ### Predicates, scenarios, runners, and distinguishing environments -/

/-- Acceptance predicate checking whether a `readInbox` output delivers `pkt`. -/
@[expose] public def hasDeliveredPkt {n : ℕ} {W : Type} [DecidableEq W] (pkt : W) :
    Option (SyncNetOut n W) → Bool
  | some (.inbox _ _ _ pkts) => decide (pkt ∈ pkts)
  | _ => false

/-- Acceptance predicate checking whether a `readInbox` output records `pks owner = some pk`. -/
@[expose] public def hasRegisteredKey {n : ℕ} {W : Type} (owner : Fin n) (pk : List Bool) :
    Option (SyncNetOut n W) → Bool
  | some (.inbox _ _ pks _) => decide (pks owner = some pk)
  | _ => false

/-- A plain-model execution scenario: pre-input directed relay schedule, party input sequence,
post-input directed relay schedule, target party whose inbox is polled, and acceptance predicate. -/
public structure SyncNetScenario (n : ℕ) (W : Type) : Type where
  /-- Directed `(src, dst)` relay steps before party inputs. -/
  preSched : List (Fin n × Fin n)
  /-- Ordered `(party, input)` calls between `preSched` and `postSched`. -/
  inputs : List (Fin n × SyncNetIn W)
  /-- Directed `(src, dst)` relay steps after party inputs. -/
  postSched : List (Fin n × Fin n)
  /-- Party whose final `readInbox` output is evaluated by `pred`. -/
  target : Fin n
  /-- Acceptance predicate on `target`'s `readInbox` output. -/
  pred : Option (SyncNetOut n W) → Bool

/-- Sufficient external query bound for running a single `SyncNetScenario` session. -/
@[expose] public def SyncNetScenario.queryBound {n : ℕ} {W : Type}
    (sc : SyncNetScenario n W) : ℕ :=
  2 * sc.preSched.length + sc.inputs.length + 2 * sc.postSched.length + 1

/-- Execute a directed relay schedule directly on local party state map `st`. -/
@[expose] public def runDirectSched {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (κ : ℕ) : List (Fin n × Fin n) → (Fin n → Option S) → ProbComp (Fin n → Option S)
  | [], st => pure st
  | (src, dst) :: rest, st =>
    match st src with
    | none => runDirectSched P κ rest st
    | some s => do
      let (m?, s') ← P.send κ src dst s
      let st1 := Function.update st src (some s')
      match m? with
      | none => runDirectSched P κ rest st1
      | some m =>
        match st1 dst with
        | none => runDirectSched P κ rest st1
        | some d => do
          let d' ← P.recv κ dst src m d
          runDirectSched P κ rest (Function.update st1 dst (some d'))

/-- Execute a sequence of party inputs directly on local party state map `st`. -/
@[expose] public def runDirectInputs {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (κ : ℕ) : List (Fin n × SyncNetIn W) → (Fin n → Option S) → ProbComp (Fin n → Option S)
  | [], st => pure st
  | (i, x) :: rest, st =>
    match st i with
    | none => runDirectInputs P κ rest st
    | some si => do
      let (_, si') ← P.onInput κ i x si
      runDirectInputs P κ rest (Function.update st i (some si'))

/-- Direct honest execution game of `P` on scenario `sc`: independently initialize all parties,
run `sc.preSched`, deliver `sc.inputs`, run `sc.postSched`, poll `sc.target` with `readInbox`, and
evaluate `sc.pred`. -/
@[expose] public noncomputable def PlainSyncNetProtocol.acceptGame {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (sc : SyncNetScenario n W) : Game :=
  ProbComp.eval do
    let st ← initMap P κ (List.finRange n) (fun _ => none)
    let st ← runDirectSched P κ sc.preSched st
    let st ← runDirectInputs P κ sc.inputs st
    let st ← runDirectSched P κ sc.postSched st
    match st sc.target with
    | none => pure (sc.pred none)
    | some s => do
      let (out, _) ← P.onInput κ sc.target .readInbox s
      pure (sc.pred out)

/-- Acceptance probability of an honest execution of `P` on scenario `sc`. -/
@[expose] public noncomputable def PlainSyncNetProtocol.acceptProb {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (sc : SyncNetScenario n W) : ℝ≥0 :=
  Game.succProbability (P.acceptGame κ sc)

/-- Passively relay `sched` between honest parties through the dummy adversary. -/
@[expose] public def runHonestSched {n : ℕ} {W : Type} (Msg : Type) :
    List (Fin n × Fin n) →
      ProbOracleComp (execSpec n (SyncNetIn W) (SyncNetOut n W)
        (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
        (RoutedNetR (SyncNetOut n W) (Option Msg))) Unit
  | [] => pure ()
  | (src, dst) :: rest => do
    let r ← queryAdv (.inr (.step src dst))
    match r with
    | .inr (some m) =>
      let _ ← queryAdv (.inr (.deliver src dst m))
      runHonestSched Msg rest
    | _ => runHonestSched Msg rest

/-- Deliver `ops` directly to the corresponding honest parties. -/
@[expose] public def runHonestInputs {n : ℕ} {W : Type} (Msg : Type) :
    List (Fin n × SyncNetIn W) →
      ProbOracleComp (execSpec n (SyncNetIn W) (SyncNetOut n W)
        (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
        (RoutedNetR (SyncNetOut n W) (Option Msg))) Unit
  | [] => pure ()
  | (i, x) :: rest => do
    let _ ← queryParty i x
    runHonestInputs Msg rest

/-- Honest passive-relay environment at `C = empty` executing scenario `sc kappa`. -/
@[expose] public def honestEnv {n : ℕ} {W : Type} (Msg : Type) (sc : ℕ → SyncNetScenario n W) :
    Environment n (SyncNetIn W) (SyncNetOut n W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)) :=
  fun κ _ => do
    runHonestSched Msg (sc κ).preSched
    runHonestInputs Msg (sc κ).inputs
    runHonestSched Msg (sc κ).postSched
    let out ← queryParty (sc κ).target .readInbox
    pure ((sc κ).pred out)

/-- Replay `sched` with only party `active` routed through the protocol oracle and all other
parties `p != active` simulated locally in `loc`. -/
@[expose] public def runForgeSched {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (κ : ℕ) (active : Fin n) : List (Fin n × Fin n) → (Fin n → Option S) →
      ProbOracleComp (execSpec n (SyncNetIn W) (SyncNetOut n W)
        (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
        (RoutedNetR (SyncNetOut n W) (Option Msg))) (Fin n → Option S)
  | [], loc => pure loc
  | (src, dst) :: rest, loc =>
    if src = active then do
      let r ← queryAdv (.inr (.step active dst))
      match r with
      | .inr (some m) =>
        if dst = active then do
          let _ ← queryAdv (.inr (.deliver active active m))
          runForgeSched P κ active rest loc
        else
          match loc dst with
          | none => runForgeSched P κ active rest loc
          | some d => do
            let d' ← ProbOracleComp.sample (P.recv κ dst active m d)
            runForgeSched P κ active rest (Function.update loc dst (some d'))
      | _ => runForgeSched P κ active rest loc
    else
      match loc src with
      | none => runForgeSched P κ active rest loc
      | some s => do
        let (m?, s') ← ProbOracleComp.sample (P.send κ src dst s)
        let loc1 := Function.update loc src (some s')
        match m? with
        | none => runForgeSched P κ active rest loc1
        | some m =>
          if dst = active then do
            let _ ← queryAdv (.inr (.deliver src active m))
            runForgeSched P κ active rest loc1
          else
            match loc1 dst with
            | none => runForgeSched P κ active rest loc1
            | some d => do
              let d' ← ProbOracleComp.sample (P.recv κ dst src m d)
              runForgeSched P κ active rest (Function.update loc1 dst (some d'))

/-- Replay `ops` with only party `active` queried via `queryParty` and all other parties simulated
locally in `loc`. -/
@[expose] public def runForgeInputs {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (κ : ℕ) (active : Fin n) : List (Fin n × SyncNetIn W) → (Fin n → Option S) →
      ProbOracleComp (execSpec n (SyncNetIn W) (SyncNetOut n W)
        (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
        (RoutedNetR (SyncNetOut n W) (Option Msg))) (Fin n → Option S)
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
`p != active`, replay `preSched`, `inputs`, and `postSched`, read `sc.target`'s inbox (via
`queryParty` if `sc.target = active`, otherwise locally), and evaluate `sc.pred`. -/
@[expose] public def runForgeSession {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (κ : ℕ) (active : Fin n) (sc : SyncNetScenario n W) :
      ProbOracleComp (execSpec n (SyncNetIn W) (SyncNetOut n W)
        (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
        (RoutedNetR (SyncNetOut n W) (Option Msg))) Bool := do
  let loc ← ProbOracleComp.sample (initMap P κ ((List.finRange n).erase active) (fun _ => none))
  let loc ← runForgeSched P κ active sc.preSched loc
  let loc ← runForgeInputs P κ active sc.inputs loc
  let loc ← runForgeSched P κ active sc.postSched loc
  if sc.target = active then do
    let out ← queryParty active .readInbox
    pure (sc.pred out)
  else
    match loc sc.target with
    | none => pure (sc.pred none)
    | some s => do
      let (out, _) ← ProbOracleComp.sample (P.onInput κ sc.target .readInbox s)
      pure (sc.pred out)

/-- Active impersonation environment at `C = empty`: keeps only `(sc kappa).target` active in the
real execution and simulates every other party locally (never activating any peer). -/
@[expose] public def forgeEnv {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (sc : ℕ → SyncNetScenario n W) :
    Environment n (SyncNetIn W) (SyncNetOut n W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)) :=
  fun κ _ => runForgeSession P κ (sc κ).target (sc κ)

/-- Two-session active MITM environment at `C = empty`: runs Session A with only `sender` active
on `scA kappa`, runs Session B with only `target` active on `scB kappa`, and outputs `okA && okB`.
When `sender != target`, the two honest parties are disjoint. -/
@[expose] public def mitmEnv {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (sender target : Fin n) (scA scB : ℕ → SyncNetScenario n W) :
    Environment n (SyncNetIn W) (SyncNetOut n W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)) :=
  fun κ _ => do
    let okA ← runForgeSession P κ sender (scA κ)
    let okB ← runForgeSession P κ target (scB κ)
    pure (okA && okB)

/-! ### External and total query budgets -/

private theorem extQB_runHonestSched {n : ℕ} {W : Type} (Msg : Type)
    (sched : List (Fin n × Fin n)) :
    ProbOracleComp.IsQueryBounded (runHonestSched (W := W) Msg sched) (2 * sched.length) := by
  induction sched with
  | nil => exact OracleComp.IsCostBounded.pure () 0
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    dsimp only [runHonestSched, List.length_cons]
    refine (ProbOracleComp.isCostBounded_query_bind (n := 2 * rest.length + 1) ?_).mono
      (by omega)
    intro r
    rcases r with _ | (_ | m)
    · exact ih.mono (by omega)
    · exact ih.mono (by omega)
    · exact ProbOracleComp.isCostBounded_query_bind (n := 2 * rest.length) (fun _ => ih)

private theorem extQB_runHonestInputs {n : ℕ} {W : Type} (Msg : Type)
    (ops : List (Fin n × SyncNetIn W)) :
    ProbOracleComp.IsQueryBounded (runHonestInputs Msg ops) ops.length := by
  induction ops with
  | nil => exact OracleComp.IsCostBounded.pure () 0
  | cons p rest ih =>
    rcases p with ⟨i, x⟩
    dsimp only [runHonestInputs, List.length_cons]
    exact ProbOracleComp.isCostBounded_query_bind (n := rest.length) fun _ => ih

/-- External query budget `(sc kappa).queryBound` for `honestEnv`. -/
public theorem isExtQueryBounded_honestEnv {n : ℕ} {W : Type} (Msg : Type)
    (sc : ℕ → SyncNetScenario n W) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (honestEnv Msg sc κ z) (sc κ).queryBound := by
  dsimp only [honestEnv, SyncNetScenario.queryBound]
  refine ((extQB_runHonestSched Msg (sc κ).preSched).bind fun _ =>
    (extQB_runHonestInputs Msg (sc κ).inputs).bind fun _ =>
      (extQB_runHonestSched Msg (sc κ).postSched).bind fun _ =>
        ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private theorem qb_queryAdv {n : ℕ} {W Msg : Type}
    (q : RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg)) :
    OracleComp.IsQueryBounded (queryAdv (n := n) (In := SyncNetIn W) (Out := SyncNetOut n W)
      (AdvQ := RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (AdvR := RoutedNetR (SyncNetOut n W) (Option Msg)) q) 1 :=
  OracleComp.IsCostBounded.query _

private theorem qb_queryParty {n : ℕ} {W Msg : Type} (i : Fin n) (x : SyncNetIn W) :
    OracleComp.IsQueryBounded (queryParty (n := n) (In := SyncNetIn W) (Out := SyncNetOut n W)
      (AdvQ := RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (AdvR := RoutedNetR (SyncNetOut n W) (Option Msg)) i x) 1 :=
  OracleComp.IsCostBounded.query _

private theorem extQB_runForgeSched {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (κ : ℕ) (active : Fin n) (sched : List (Fin n × Fin n)) (loc : Fin n → Option S) :
    ProbOracleComp.IsQueryBounded (runForgeSched P κ active sched loc) (2 * sched.length) := by
  induction sched generalizing loc with
  | nil => exact OracleComp.IsCostBounded.pure loc 0
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    dsimp only [runForgeSched, List.length_cons]
    by_cases hs : src = active
    · simp only [hs, ↓reduceIte]
      refine (ProbOracleComp.isCostBounded_query_bind (n := 2 * rest.length + 1) ?_).mono
        (by omega)
      rintro (_ | (_ | m))
      · exact (ih loc).mono (by omega)
      · exact (ih loc).mono (by omega)
      · by_cases hd : dst = active
        · simp only [hd, ↓reduceIte]
          exact ProbOracleComp.isCostBounded_query_bind (n := 2 * rest.length) fun _ => ih loc
        · simp only [hd, ↓reduceIte]
          cases loc dst with
          | none => exact (ih loc).mono (by omega)
          | some d =>
            exact (ProbOracleComp.isCostBounded_sample_bind fun d' => ih _).mono (by omega)
    · simp only [hs, ↓reduceIte]
      cases loc src with
      | none => exact (ih loc).mono (by omega)
      | some s =>
        refine (ProbOracleComp.isCostBounded_sample_bind (n := 2 * rest.length + 1)
          fun ⟨m?, s'⟩ => ?_).mono (by omega)
        cases m? with
        | none => exact (ih _).mono (Nat.le_succ _)
        | some m =>
          by_cases hd : dst = active
          · simp only [hd, ↓reduceIte]
            exact ProbOracleComp.isCostBounded_query_bind (n := 2 * rest.length) fun _ => ih _
          · simp only [hd, ↓reduceIte]
            cases Function.update loc src (some s') dst with
            | none => exact (ih _).mono (Nat.le_succ _)
            | some d =>
              exact (ProbOracleComp.isCostBounded_sample_bind (n := 2 * rest.length)
                fun _ => ih _).mono (Nat.le_succ _)

private theorem extQB_runForgeInputs {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (κ : ℕ) (active : Fin n) (ops : List (Fin n × SyncNetIn W)) (loc : Fin n → Option S) :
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
      | some si =>
        exact (ProbOracleComp.isCostBounded_sample_bind fun ⟨_, _⟩ => ih _).mono (by omega)

private theorem extQB_runForgeSession {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (κ : ℕ) (active : Fin n) (sc : SyncNetScenario n W) :
    ProbOracleComp.IsQueryBounded (runForgeSession P κ active sc) sc.queryBound := by
  dsimp only [runForgeSession, SyncNetScenario.queryBound]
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
public theorem isExtQueryBounded_forgeEnv {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (sc : ℕ → SyncNetScenario n W) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (forgeEnv P sc κ z) (sc κ).queryBound :=
  extQB_runForgeSession P κ (sc κ).target (sc κ)

/-- External query budget `(scA kappa).queryBound + (scB kappa).queryBound` for `mitmEnv`
(independent of `P`'s internal coin counts). -/
public theorem isExtQueryBounded_mitmEnv {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (sender target : Fin n)
    (scA scB : ℕ → SyncNetScenario n W) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (mitmEnv P sender target scA scB κ z)
      ((scA κ).queryBound + (scB κ).queryBound) :=
  (extQB_runForgeSession P κ sender (scA κ)).bind fun _ =>
    (extQB_runForgeSession P κ target (scB κ)).bind_pure

private theorem totalQB_runForgeSched {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (κ : ℕ) (active : Fin n) {tStep : ℕ}
    (hS : ∀ src dst s, (P.send κ src dst s).IsQueryBounded tStep)
    (hR : ∀ dst src m s, (P.recv κ dst src m s).IsQueryBounded tStep)
    (sched : List (Fin n × Fin n)) (loc : Fin n → Option S) :
    OracleComp.IsQueryBounded (runForgeSched P κ active sched loc)
      (2 * sched.length * (tStep + 1)) := by
  induction sched generalizing loc with
  | nil => exact (OracleComp.IsCostBounded.pure loc 0).mono (by simp)
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    dsimp only [runForgeSched, List.length_cons]
    have hmul : 2 * (rest.length + 1) * (tStep + 1) =
        2 * (tStep + 1) + 2 * rest.length * (tStep + 1) := by ring
    rw [hmul]
    by_cases hs : src = active
    · simp only [hs, ↓reduceIte]
      refine ((qb_queryAdv (.inr (.step active dst))).bind
        (m := tStep + 1 + 2 * rest.length * (tStep + 1)) fun r => ?_).mono (by omega)
      rcases r with _ | (_ | m)
      · exact (ih loc).mono (Nat.le_add_left _ _)
      · exact (ih loc).mono (Nat.le_add_left _ _)
      · by_cases hd : dst = active
        · simp only [hd, ↓reduceIte]
          exact ((qb_queryAdv (.inr (.deliver active active m))).bind fun _ =>
            ih loc).mono (Nat.add_le_add_right (by omega) _)
        · simp only [hd, ↓reduceIte]
          cases loc dst with
          | none => exact (ih loc).mono (Nat.le_add_left _ _)
          | some d => exact ((Machine.isQueryBounded_sample (hR dst active m d)).bind fun _ =>
              ih _).mono (Nat.add_le_add_right (Nat.le_succ _) _)
    · simp only [hs, ↓reduceIte]
      cases loc src with
      | none => exact (ih loc).mono (by omega)
      | some s =>
        refine ((Machine.isQueryBounded_sample (hS src dst s)).bind
          (m := tStep + 1 + 2 * rest.length * (tStep + 1)) fun ⟨m?, s'⟩ => ?_).mono (by omega)
        cases m? with
        | none => exact (ih _).mono (Nat.le_add_left _ _)
        | some m =>
          by_cases hd : dst = active
          · simp only [hd, ↓reduceIte]
            exact ((qb_queryAdv (.inr (.deliver src active m))).bind fun _ =>
              ih _).mono (Nat.add_le_add_right (by omega) _)
          · simp only [hd, ↓reduceIte]
            cases Function.update loc src (some s') dst with
            | none => exact (ih _).mono (Nat.le_add_left _ _)
            | some d => exact ((Machine.isQueryBounded_sample (hR dst src m d)).bind fun _ =>
                ih _).mono (Nat.add_le_add_right (Nat.le_succ _) _)

private theorem totalQB_runForgeInputs {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (κ : ℕ) (active : Fin n) {tStep : ℕ}
    (hIn : ∀ i x s, (P.onInput κ i x s).IsQueryBounded tStep)
    (ops : List (Fin n × SyncNetIn W)) (loc : Fin n → Option S) :
    OracleComp.IsQueryBounded (runForgeInputs P κ active ops loc)
      (ops.length * (tStep + 1)) := by
  induction ops generalizing loc with
  | nil => exact (OracleComp.IsCostBounded.pure loc 0).mono (by simp)
  | cons p rest ih =>
    rcases p with ⟨i, x⟩
    dsimp only [runForgeInputs, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    by_cases hi : i = active
    · simp only [hi, ↓reduceIte]
      exact ((qb_queryParty active x).bind fun _ => ih loc).mono (by omega)
    · simp only [hi, ↓reduceIte]
      cases loc i with
      | none => exact (ih loc).mono (by omega)
      | some si =>
        exact ((Machine.isQueryBounded_sample (hIn i x si)).bind fun ⟨_, _⟩ => ih _).mono (by omega)

private theorem totalQB_runForgeSession {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (active : Fin n) (sc : SyncNetScenario n W)
    {tInit tStep : ℕ}
    (hInit : ∀ i, (P.init κ i).IsQueryBounded tInit)
    (hIn : ∀ i x s, (P.onInput κ i x s).IsQueryBounded tStep)
    (hS : ∀ src dst s, (P.send κ src dst s).IsQueryBounded tStep)
    (hR : ∀ dst src m s, (P.recv κ dst src m s).IsQueryBounded tStep) :
    OracleComp.IsQueryBounded (runForgeSession P κ active sc)
      (n * tInit + sc.queryBound * (tStep + 1)) := by
  dsimp only [runForgeSession, SyncNetScenario.queryBound]
  have hlen : ((List.finRange n).erase active).length ≤ n := by
    calc ((List.finRange n).erase active).length ≤ (List.finRange n).length :=
          List.length_erase_le
      _ = n := List.length_finRange
  have hinit := Machine.isQueryBounded_sample
    (I := execSpec n (SyncNetIn W) (SyncNetOut n W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)))
    (qb_initMap P κ hInit ((List.finRange n).erase active) (fun _ => none))
  have htail : ∀ loc3 : Fin n → Option S,
      OracleComp.IsQueryBounded
        (if sc.target = active then do
            let out ← queryParty active SyncNetIn.readInbox
            pure (sc.pred out)
          else
            match loc3 sc.target with
            | none => pure (sc.pred none)
            | some s => do
              let (out, _) ← ProbOracleComp.sample (P.onInput κ sc.target SyncNetIn.readInbox s)
              pure (sc.pred out)) (tStep + 1) := fun loc3 => by
    by_cases ht : sc.target = active
    · simp only [ht, ↓reduceIte]
      exact (qb_queryParty (Msg := Msg) active .readInbox).bind_pure.mono (Nat.le_add_left 1 tStep)
    · simp only [ht, ↓reduceIte]
      cases loc3 sc.target with
      | none => exact OracleComp.IsCostBounded.pure _ _
      | some s =>
        exact (Machine.isQueryBounded_sample (hIn sc.target .readInbox s)).bind_pure.mono
          (Nat.le_succ tStep)
  refine (hinit.bind fun loc =>
    (totalQB_runForgeSched P κ active hS hR sc.preSched loc).bind fun loc1 =>
      (totalQB_runForgeInputs P κ active hIn sc.inputs loc1).bind fun loc2 =>
        (totalQB_runForgeSched P κ active hS hR sc.postSched loc2).bind htail).mono ?_
  have hm : ((List.finRange n).erase active).length * tInit ≤ n * tInit :=
    Nat.mul_le_mul_right tInit hlen
  have hsum : (2 * sc.preSched.length + sc.inputs.length + 2 * sc.postSched.length + 1) *
      (tStep + 1) =
    2 * sc.preSched.length * (tStep + 1) + sc.inputs.length * (tStep + 1) +
      2 * sc.postSched.length * (tStep + 1) + (tStep + 1) := by ring
  omega

/-- Total call budget (private samples plus external queries) for `forgeEnv`. -/
public theorem isQueryBounded_forgeEnv {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (sc : ℕ → SyncNetScenario n W) (κ : ℕ) (z : List Bool)
    {tInit tStep : ℕ}
    (hInit : ∀ i, (P.init κ i).IsQueryBounded tInit)
    (hIn : ∀ i x s, (P.onInput κ i x s).IsQueryBounded tStep)
    (hS : ∀ src dst s, (P.send κ src dst s).IsQueryBounded tStep)
    (hR : ∀ dst src m s, (P.recv κ dst src m s).IsQueryBounded tStep) :
    OracleComp.IsQueryBounded (forgeEnv P sc κ z)
      (n * tInit + (sc κ).queryBound * (tStep + 1)) :=
  totalQB_runForgeSession P κ (sc κ).target (sc κ) hInit hIn hS hR

/-- Total call budget (private samples plus external queries) for `mitmEnv`. -/
public theorem isQueryBounded_mitmEnv {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (sender target : Fin n)
    (scA scB : ℕ → SyncNetScenario n W) (κ : ℕ) (z : List Bool)
    {tInit tStep : ℕ}
    (hInit : ∀ i, (P.init κ i).IsQueryBounded tInit)
    (hIn : ∀ i x s, (P.onInput κ i x s).IsQueryBounded tStep)
    (hS : ∀ src dst s, (P.send κ src dst s).IsQueryBounded tStep)
    (hR : ∀ dst src m s, (P.recv κ dst src m s).IsQueryBounded tStep) :
    OracleComp.IsQueryBounded (mitmEnv P sender target scA scB κ z)
      (2 * (n * tInit) + ((scA κ).queryBound + (scB κ).queryBound) * (tStep + 1)) :=
  ((totalQB_runForgeSession P κ sender (scA κ) hInit hIn hS hR).bind fun _ =>
    (totalQB_runForgeSession P κ target (scB κ) hInit hIn hS hR).bind_pure).mono (by
      rw [Nat.add_mul]
      omega)

end Cslib.Crypto.Protocols.UC.SyncNetImpossibility
