/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthenticatedEncryption
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Definitions for Plain-Model Unauthenticated-Network AE Impossibility

This module defines the plain-model two-party unauthenticated-network symmetric AE protocol
interface `PlainAEProtocol`, its UC wrapper `PlainAEProtocol.toProtocol` (independent per-party
initialization, empty initial network state, honest party outputs never overwritten), schedule
runners (`runDirectSched`, `runHonestSched`, `runForgeSched`), honest delivery game (`acceptGame`,
`acceptProb`), distinguishing environments (`honestAEEnv`, `forgeAEEnv`), and call/query budgets
supporting `CslibFrontier.Crypto.Protocols.UC.Impossibility.AuthenticatedEncryption`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AE.PlainAEProtocol`, `PlainAENetQ`, `AERelayDir`: plain-model
  unauthenticated-network two-party AE protocol interface, network queries, and relay directions.
* `Cslib.Crypto.Protocols.UC.AE.PlainAEProtocol.toProtocol`: UC protocol wrapper with independent
  per-party initialization and empty initial network state.
* `Cslib.Crypto.Protocols.UC.AE.runDirectSched`, `runHonestSched`, `runForgeSched`: direct,
  passive-relay, and sender-impersonating schedule runners.
* `Cslib.Crypto.Protocols.UC.AE.PlainAEProtocol.acceptGame`,
  `PlainAEProtocol.acceptProb`: honest execution game and delivery probability.
* `Cslib.Crypto.Protocols.UC.AE.honestAEEnv`, `forgeAEEnv`: passive honest environment and
  active unauthenticated-network impersonation environment at `C = empty`.

## Main results

* `Cslib.Crypto.Protocols.UC.AE.PlainAEProtocol.toProtocol_isBounded`,
  `PlainAEProtocol.toProtocol_polyBounded`: per-activation and polynomial protocol call budgets.
* `Cslib.Crypto.Protocols.UC.AE.isExtQueryBounded_honestAEEnv`,
  `isExtQueryBounded_forgeAEEnv`: external query budgets `2 * |pre| + 2 * |post| + 2` and
  `|pre| + |post| + 1`.
* `Cslib.Crypto.Protocols.UC.AE.isQueryBounded_forgeAEEnv`: total call budget (private coins plus
  external queries) for `forgeAEEnv`.
-/

namespace Cslib.Crypto.Protocols.UC.AE

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Plain-model two-party unauthenticated-network AE protocol -/

/-- Plain-model two-party symmetric AE protocol over an unauthenticated point-to-point network,
with independent per-party initializers `init0`, `init1` and no shared setup. -/
public structure PlainAEProtocol (S0 S1 Msg : Type) : Type where
  /-- Independent initialization sampler for sender `0`. -/
  init0 : ℕ → ProbComp S0
  /-- Independent initialization sampler for receiver `1`. -/
  init1 : ℕ → ProbComp S1
  /-- Party-port transition of sender `0`. -/
  onInput0 : ℕ → AEInput → S0 → ProbComp (Option AEOutput × S0)
  /-- Party-port transition of receiver `1`. -/
  onInput1 : ℕ → AEInput → S1 → ProbComp (Option AEOutput × S1)
  /-- Outgoing network-message step of sender `0`. -/
  send0 : ℕ → S0 → ProbComp (Option Msg × S0)
  /-- Incoming network-message step of sender `0`. -/
  recv0 : ℕ → Msg → S0 → ProbComp S0
  /-- Outgoing network-message step of receiver `1`. -/
  send1 : ℕ → S1 → ProbComp (Option Msg × S1)
  /-- Incoming network-message step of receiver `1`. -/
  recv1 : ℕ → Msg → S1 → ProbComp S1

/-- Unauthenticated point-to-point network queries for `PlainAEProtocol`: the adversary may pull
outgoing messages from either party and deliver arbitrary messages to either party. -/
public inductive PlainAENetQ (Msg : Type) : Type
  | step0To1
  | deliverTo1 (msg : Msg)
  | step1To0
  | deliverTo0 (msg : Msg)
  deriving DecidableEq, Repr

/-- A single message-relay direction between sender `0` and receiver `1`. -/
public inductive AERelayDir : Type
  | toRecv
  | toSender
  deriving DecidableEq, Repr

/-- UC protocol wrapper for `P : PlainAEProtocol S0 S1 Msg` over an unauthenticated network with
independent per-party initialization and empty initial network state. Party inputs delegate
directly to `P.onInput0` / `P.onInput1` without overwriting honest outputs. -/
@[expose] public def PlainAEProtocol.toProtocol {S0 S1 Msg : Type}
    (P : PlainAEProtocol S0 S1 Msg) :
    Protocol 2 AEInput AEOutput (PlainAENetQ Msg) (Option Msg) :=
  fun κ _ =>
    { State := S0 × S1
      init := do
        let s0 ← P.init0 κ
        let s1 ← P.init1 κ
        pure (s0, s1)
      handle := fun q st =>
        match q with
        | .inl (i, x) =>
          if i = 0 then
            ProbOracleComp.sample do
              let (o, s0') ← P.onInput0 κ x st.1
              pure (o, (s0', st.2))
          else
            ProbOracleComp.sample do
              let (o, s1') ← P.onInput1 κ x st.2
              pure (o, (st.1, s1'))
        | .inr nq =>
          match nq with
          | .step0To1 =>
            ProbOracleComp.sample do
              let (m?, s0') ← P.send0 κ st.1
              pure (m?, (s0', st.2))
          | .deliverTo1 m =>
            ProbOracleComp.sample do
              let s1' ← P.recv1 κ m st.2
              pure (none, (st.1, s1'))
          | .step1To0 =>
            ProbOracleComp.sample do
              let (m?, s1') ← P.send1 κ st.2
              pure (m?, (st.1, s1'))
          | .deliverTo0 m =>
            ProbOracleComp.sample do
              let s0' ← P.recv0 κ m st.1
              pure (none, (s0', st.2)) }

/-! ### Protocol call budgets -/

/-- Per-activation call budget for `PlainAEProtocol.toProtocol` from pointwise `ProbComp` call
budgets on the initializer and transition samplers. -/
public theorem PlainAEProtocol.toProtocol_isBounded {S0 S1 Msg : Type}
    (P : PlainAEProtocol S0 S1 Msg) (κ : ℕ) (C : Finset (Fin 2)) {t0 t1 tStep : ℕ}
    (h0 : (P.init0 κ).IsQueryBounded t0) (h1 : (P.init1 κ).IsQueryBounded t1)
    (hIn0 : ∀ x s, (P.onInput0 κ x s).IsQueryBounded tStep)
    (hIn1 : ∀ x s, (P.onInput1 κ x s).IsQueryBounded tStep)
    (hS0 : ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep)
    (hS1 : ∀ s, (P.send1 κ s).IsQueryBounded tStep)
    (hR1 : ∀ m s, (P.recv1 κ m s).IsQueryBounded tStep) :
    (P.toProtocol κ C).IsBounded (max (t0 + t1) tStep) := by
  refine ⟨?_, fun q st => ?_⟩
  · exact ((h0.bind fun s0 =>
      h1.bind fun s1 => OracleComp.IsCostBounded.pure (s0, s1) 0).mono (by omega))
  · rcases q with ⟨i, x⟩ | nq
    · by_cases hi : i = 0
      · simp only [PlainAEProtocol.toProtocol, hi, ↓reduceIte]
        exact (Machine.isQueryBounded_sample (hIn0 x st.1).bind_pure).mono (le_max_right _ _)
      · simp only [PlainAEProtocol.toProtocol, hi, ↓reduceIte]
        exact (Machine.isQueryBounded_sample (hIn1 x st.2).bind_pure).mono (le_max_right _ _)
    · cases nq with
      | step0To1 =>
        exact (Machine.isQueryBounded_sample (hS0 st.1).bind_pure).mono (le_max_right _ _)
      | deliverTo1 m =>
        exact (Machine.isQueryBounded_sample (hR1 m st.2).bind_pure).mono (le_max_right _ _)
      | step1To0 =>
        exact (Machine.isQueryBounded_sample (hS1 st.2).bind_pure).mono (le_max_right _ _)
      | deliverTo0 m =>
        exact (Machine.isQueryBounded_sample (hR0 m st.1).bind_pure).mono (le_max_right _ _)

/-- Polynomial call budget for `PlainAEProtocol.toProtocol` from polynomial `ProbComp` call budgets
on the initializer and transition samplers. -/
public theorem PlainAEProtocol.toProtocol_polyBounded {S0 S1 Msg : Type}
    (P : PlainAEProtocol S0 S1 Msg) (p0 p1 pStep : Polynomial ℕ)
    (h0 : ∀ κ, (P.init0 κ).IsQueryBounded (p0.eval κ))
    (h1 : ∀ κ, (P.init1 κ).IsQueryBounded (p1.eval κ))
    (hIn0 : ∀ κ x s, (P.onInput0 κ x s).IsQueryBounded (pStep.eval κ))
    (hIn1 : ∀ κ x s, (P.onInput1 κ x s).IsQueryBounded (pStep.eval κ))
    (hS0 : ∀ κ s, (P.send0 κ s).IsQueryBounded (pStep.eval κ))
    (hR0 : ∀ κ m s, (P.recv0 κ m s).IsQueryBounded (pStep.eval κ))
    (hS1 : ∀ κ s, (P.send1 κ s).IsQueryBounded (pStep.eval κ))
    (hR1 : ∀ κ m s, (P.recv1 κ m s).IsQueryBounded (pStep.eval κ)) :
    P.toProtocol.PolyBounded (p0 + p1 + pStep) := fun κ C =>
  (P.toProtocol_isBounded κ C (h0 κ) (h1 κ) (hIn0 κ) (hIn1 κ)
    (hS0 κ) (hR0 κ) (hS1 κ) (hR1 κ)).mono <| by
      simp only [Polynomial.eval_add]
      omega

/-! ### Schedule runners, acceptance game, and distinguishing environments -/

/-- Execute `sched` directly on local sender and receiver states `(s0, s1)`. -/
@[expose] public def runDirectSched {S0 S1 Msg : Type} (P : PlainAEProtocol S0 S1 Msg) (κ : ℕ) :
    List AERelayDir → S0 → S1 → ProbComp (S0 × S1)
  | [], s0, s1 => pure (s0, s1)
  | .toRecv :: rest, s0, s1 => do
    let (m?, s0') ← P.send0 κ s0
    match m? with
    | some m =>
      let s1' ← P.recv1 κ m s1
      runDirectSched P κ rest s0' s1'
    | none => runDirectSched P κ rest s0' s1
  | .toSender :: rest, s0, s1 => do
    let (m?, s1') ← P.send1 κ s1
    match m? with
    | some m =>
      let s0' ← P.recv0 κ m s0
      runDirectSched P κ rest s0' s1'
    | none => runDirectSched P κ rest s0 s1'

/-- Honest execution game: initialize sender `0` and receiver `1` independently, run `preSched`,
submit `AEInput.send m` to sender `0`, run `postSched`, poll receiver `1`, and check whether
receiver `1` outputs `some (.received (some m))`. -/
@[expose] public noncomputable def PlainAEProtocol.acceptGame {S0 S1 Msg : Type}
    (P : PlainAEProtocol S0 S1 Msg) (κ : ℕ) (preSched postSched : List AERelayDir)
    (m : List Bool) : Game :=
  ProbComp.eval do
    let s0 ← P.init0 κ
    let s1 ← P.init1 κ
    let (s0, s1) ← runDirectSched P κ preSched s0 s1
    let (_, s0) ← P.onInput0 κ (.send m) s0
    let (_, s1) ← runDirectSched P κ postSched s0 s1
    let (out, _) ← P.onInput1 κ .poll s1
    pure (decide (out = some (.received (some m))))

/-- Delivery probability of an honest execution of `P` along `(preSched, postSched)`. -/
@[expose] public noncomputable def PlainAEProtocol.acceptProb {S0 S1 Msg : Type}
    (P : PlainAEProtocol S0 S1 Msg) (κ : ℕ) (preSched postSched : List AERelayDir)
    (m : List Bool) : ℝ≥0 :=
  Game.succProbability (P.acceptGame κ preSched postSched m)

/-- Passively relay `sched` between honest parties `0` and `1` through the dummy adversary. -/
@[expose] public def runHonestSched (Msg : Type) :
    List AERelayDir →
      ProbOracleComp (execSpec 2 AEInput AEOutput (RoutedNetQ 2 AEInput (PlainAENetQ Msg))
        (RoutedNetR AEOutput (Option Msg))) Unit
  | [] => pure ()
  | .toRecv :: rest => do
    let r ← queryAdv (.inr .step0To1)
    match r with
    | .inr (some m) =>
      let _ ← queryAdv (.inr (.deliverTo1 m))
      runHonestSched Msg rest
    | _ => runHonestSched Msg rest
  | .toSender :: rest => do
    let r ← queryAdv (.inr .step1To0)
    match r with
    | .inr (some m) =>
      let _ ← queryAdv (.inr (.deliverTo0 m))
      runHonestSched Msg rest
    | _ => runHonestSched Msg rest

/-- Replay `sched` from a locally simulated sender state `s0` against receiver `1` via the
unauthenticated network queries `step1To0` and `deliverTo1` (never contacting party `0`). -/
@[expose] public def runForgeSched {S0 S1 Msg : Type} (P : PlainAEProtocol S0 S1 Msg) (κ : ℕ) :
    List AERelayDir → S0 →
      ProbOracleComp (execSpec 2 AEInput AEOutput (RoutedNetQ 2 AEInput (PlainAENetQ Msg))
        (RoutedNetR AEOutput (Option Msg))) S0
  | [], s0 => pure s0
  | .toRecv :: rest, s0 => do
    let (m?, s0') ← ProbOracleComp.sample (P.send0 κ s0)
    match m? with
    | some m =>
      let _ ← queryAdv (.inr (.deliverTo1 m))
      runForgeSched P κ rest s0'
    | none => runForgeSched P κ rest s0'
  | .toSender :: rest, s0 => do
    let r ← queryAdv (.inr .step1To0)
    match r with
    | .inr (some m) =>
      let s0' ← ProbOracleComp.sample (P.recv0 κ m s0)
      runForgeSched P κ rest s0'
    | _ => runForgeSched P κ rest s0

/-- Honest passive-relay environment at `C = empty`: relays `preSched`, inputs `send (msg kappa)` to
party `0`, relays `postSched`, polls party `1`, and checks for `some (.received (some (msg
kappa)))`. -/
@[expose] public def honestAEEnv (Msg : Type) (preSched postSched : ℕ → List AERelayDir)
    (msg : ℕ → List Bool) :
    Environment 2 AEInput AEOutput
      (RoutedNetQ 2 AEInput (PlainAENetQ Msg)) (RoutedNetR AEOutput (Option Msg)) :=
  fun κ _ => do
    runHonestSched Msg (preSched κ)
    let _ ← queryParty 0 (.send (msg κ))
    runHonestSched Msg (postSched κ)
    let out ← queryParty 1 .poll
    pure (decide (out = some (.received (some (msg κ)))))

/-- Active impersonation environment at `C = empty`: never activates party `0`, runs a local copy
of sender `0` through `preSched`, `send (msg kappa)`, and `postSched` against honest receiver `1`
via the unauthenticated network, polls party `1`, and checks for `some (.received (some (msg
kappa)))`. -/
@[expose] public def forgeAEEnv {S0 S1 Msg : Type} (P : PlainAEProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List AERelayDir) (msg : ℕ → List Bool) :
    Environment 2 AEInput AEOutput
      (RoutedNetQ 2 AEInput (PlainAENetQ Msg)) (RoutedNetR AEOutput (Option Msg)) :=
  fun κ _ => do
    let s0 ← ProbOracleComp.sample (P.init0 κ)
    let s0 ← runForgeSched P κ (preSched κ) s0
    let (_, s0) ← ProbOracleComp.sample (P.onInput0 κ (.send (msg κ)) s0)
    let _ ← runForgeSched P κ (postSched κ) s0
    let out ← queryParty 1 .poll
    pure (decide (out = some (.received (some (msg κ)))))

/-! ### External and total query budgets -/

private theorem extQB_runHonestSched (Msg : Type) (sched : List AERelayDir) :
    ProbOracleComp.IsQueryBounded (runHonestSched Msg sched) (2 * sched.length) := by
  induction sched with
  | nil => exact OracleComp.IsCostBounded.pure () 0
  | cons dir rest ih =>
    cases dir <;> dsimp only [runHonestSched, List.length_cons]
    all_goals
      refine (ProbOracleComp.isCostBounded_query_bind (n := 2 * rest.length + 1) ?_).mono
        (by omega)
      intro r
      rcases r with _ | (_ | m)
      · exact ih.mono (by omega)
      · exact ih.mono (by omega)
      · exact ProbOracleComp.isCostBounded_query_bind (n := 2 * rest.length) (fun _ => ih)

private theorem extQB_runForgeSched {S0 S1 Msg : Type} (P : PlainAEProtocol S0 S1 Msg)
    (κ : ℕ) (sched : List AERelayDir) (s0 : S0) :
    ProbOracleComp.IsQueryBounded (runForgeSched P κ sched s0) sched.length := by
  induction sched generalizing s0 with
  | nil => exact OracleComp.IsCostBounded.pure s0 0
  | cons dir rest ih =>
    cases dir with
    | toRecv =>
      dsimp only [runForgeSched, List.length_cons]
      refine ProbOracleComp.isCostBounded_sample_bind fun ⟨m?, s0'⟩ => ?_
      cases m? with
      | none => exact (ih s0').mono (by omega)
      | some _ =>
        exact ProbOracleComp.isCostBounded_query_bind (n := rest.length) fun _ => ih s0'
    | toSender =>
      dsimp only [runForgeSched, List.length_cons]
      refine ProbOracleComp.isCostBounded_query_bind (n := rest.length) fun r => ?_
      rcases r with _ | (_ | m)
      · exact ih s0
      · exact ih s0
      · exact ProbOracleComp.isCostBounded_sample_bind fun s0' => ih s0'

private theorem totalQB_runForgeSched {S0 S1 Msg : Type} (P : PlainAEProtocol S0 S1 Msg)
    (κ : ℕ) {tStep : ℕ}
    (hS0 : ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep)
    (sched : List AERelayDir) (s0 : S0) :
    OracleComp.IsQueryBounded (runForgeSched P κ sched s0) (sched.length * (tStep + 1)) := by
  induction sched generalizing s0 with
  | nil =>
    exact (OracleComp.IsCostBounded.pure s0 0).mono (by simp)
  | cons dir rest ih =>
    cases dir with
    | toRecv =>
      dsimp only [runForgeSched, List.length_cons]
      have hs := Machine.isQueryBounded_sample
        (I := execSpec 2 AEInput AEOutput (RoutedNetQ 2 AEInput (PlainAENetQ Msg))
          (RoutedNetR AEOutput (Option Msg))) (hS0 s0)
      have hcont : ∀ p : Option Msg × S0,
          OracleComp.IsQueryBounded
            (match p.1 with
              | some m => do
                let _ ← queryAdv (n := 2) (In := AEInput) (Out := AEOutput)
                  (AdvQ := RoutedNetQ 2 AEInput (PlainAENetQ Msg))
                  (AdvR := RoutedNetR AEOutput (Option Msg))
                  (Sum.inr (PlainAENetQ.deliverTo1 m))
                runForgeSched P κ rest p.2
              | none => runForgeSched P κ rest p.2)
            (1 + rest.length * (tStep + 1)) := by
        rintro ⟨_ | m, s0'⟩
        · exact (ih s0').mono (by omega)
        · have hq : OracleComp.IsQueryBounded (queryAdv
              (n := 2) (In := AEInput) (Out := AEOutput)
              (AdvQ := RoutedNetQ 2 AEInput (PlainAENetQ Msg))
              (AdvR := RoutedNetR AEOutput (Option Msg))
              (Sum.inr (PlainAENetQ.deliverTo1 m))) 1 :=
            OracleComp.IsCostBounded.query (cost := fun _ => 1) _
          exact (hq.bind fun _ => ih s0').mono (by omega)
      exact (hs.bind hcont).mono (by
        rw [Nat.add_mul, Nat.one_mul]
        omega)
    | toSender =>
      dsimp only [runForgeSched, List.length_cons]
      have hq : OracleComp.IsQueryBounded (queryAdv
          (n := 2) (In := AEInput) (Out := AEOutput)
          (AdvQ := RoutedNetQ 2 AEInput (PlainAENetQ Msg))
          (AdvR := RoutedNetR AEOutput (Option Msg))
          (Sum.inr PlainAENetQ.step1To0)) 1 :=
        OracleComp.IsCostBounded.query (cost := fun _ => 1) _
      have hcont : ∀ r : RoutedNetR AEOutput (Option Msg),
          OracleComp.IsQueryBounded
            (match r with
              | .inr (some m) => do
                let s0' ← ProbOracleComp.sample (P.recv0 κ m s0)
                runForgeSched P κ rest s0'
              | _ => runForgeSched P κ rest s0)
            (tStep + rest.length * (tStep + 1)) := by
        rintro (_ | (_ | m))
        · exact (ih s0).mono (by omega)
        · exact (ih s0).mono (by omega)
        · exact ((Machine.isQueryBounded_sample (hR0 m s0)).bind fun s0' => ih s0').mono (by omega)
      exact (hq.bind hcont).mono (by
        rw [Nat.add_mul, Nat.one_mul]
        omega)

/-- External query budget `2 * (preSched kappa).length + 2 * (postSched kappa).length + 2` for
`honestAEEnv`. -/
public theorem isExtQueryBounded_honestAEEnv (Msg : Type)
    (preSched postSched : ℕ → List AERelayDir) (msg : ℕ → List Bool) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (honestAEEnv Msg preSched postSched msg κ z)
      (2 * (preSched κ).length + 2 * (postSched κ).length + 2) := by
  dsimp only [honestAEEnv]
  have h1 := extQB_runHonestSched Msg (preSched κ)
  have h2 := extQB_runHonestSched Msg (postSched κ)
  refine (h1.bind fun _ =>
    ProbOracleComp.isCostBounded_query_bind (n := 2 * (postSched κ).length + 1) fun _ =>
      h2.bind fun _ =>
        ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- External query budget `(preSched kappa).length + (postSched kappa).length + 1` for
`forgeAEEnv` (independent of `P`'s internal coin counts). -/
public theorem isExtQueryBounded_forgeAEEnv {S0 S1 Msg : Type} (P : PlainAEProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List AERelayDir) (msg : ℕ → List Bool) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (forgeAEEnv P preSched postSched msg κ z)
      ((preSched κ).length + (postSched κ).length + 1) := by
  dsimp only [forgeAEEnv]
  refine ProbOracleComp.isCostBounded_sample_bind fun s0 => ?_
  have h1 := extQB_runForgeSched P κ (preSched κ) s0
  refine (h1.bind fun s0' =>
    ProbOracleComp.isCostBounded_sample_bind fun ⟨_, s0''⟩ =>
      (extQB_runForgeSched P κ (postSched κ) s0'').bind fun _ =>
        ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Total call budget (private samples plus external queries) for `forgeAEEnv` when sender `0`'s
initialization and step routines are call-bounded by `t0` and `tStep`. -/
public theorem isQueryBounded_forgeAEEnv {S0 S1 Msg : Type} (P : PlainAEProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List AERelayDir) (msg : ℕ → List Bool) (κ : ℕ) (z : List Bool)
    {t0 tStep : ℕ}
    (h0 : (P.init0 κ).IsQueryBounded t0)
    (hIn0 : ∀ s, (P.onInput0 κ (.send (msg κ)) s).IsQueryBounded tStep)
    (hS0 : ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep) :
    OracleComp.IsQueryBounded (forgeAEEnv P preSched postSched msg κ z)
      (t0 + ((preSched κ).length + (postSched κ).length + 1) * (tStep + 1)) := by
  dsimp only [forgeAEEnv]
  have hinit := Machine.isQueryBounded_sample (I := execSpec 2 AEInput AEOutput
    (RoutedNetQ 2 AEInput (PlainAENetQ Msg)) (RoutedNetR AEOutput (Option Msg))) h0
  refine (hinit.bind fun s0 =>
    (totalQB_runForgeSched P κ hS0 hR0 (preSched κ) s0).bind fun s0' =>
      (Machine.isQueryBounded_sample (hIn0 s0')).bind fun ⟨_, s0''⟩ =>
        (totalQB_runForgeSched P κ hS0 hR0 (postSched κ) s0'').bind fun _ =>
          (OracleComp.IsCostBounded.query (cost := fun _ => 1)
            (Sum.inr (Sum.inl ((1 : Fin 2), AEInput.poll)))).bind
            fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by
    simp only [Nat.add_mul, Nat.one_mul]
    omega)

end Cslib.Crypto.Protocols.UC.AE
