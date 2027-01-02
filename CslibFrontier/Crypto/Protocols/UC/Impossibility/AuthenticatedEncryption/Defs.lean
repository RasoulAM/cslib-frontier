/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthenticatedEncryption
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.TwoPartyPlain
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Definitions for Plain-Model Unauthenticated-Network AE Impossibility

This module specializes the shared plain-model two-party unauthenticated-network protocol stack
(`CslibFrontier.Crypto.Protocols.UC.Impossibility.TwoPartyPlain`) to the `(AEInput, AEOutput)`
interface (`PlainAEProtocol`, `PlainAENetQ`, `AERelayDir`, `TwoPartyPlainProtocol.toProtocol`),
and defines the AE honest delivery game (`acceptGame`, `acceptProb`), distinguishing environments
(`honestAEEnv`, `forgeAEEnv`), and call/query budgets supporting
`CslibFrontier.Crypto.Protocols.UC.Impossibility.AuthenticatedEncryption`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AE.PlainAEProtocol`, `PlainAENetQ`, `AERelayDir`: plain-model
  unauthenticated-network two-party AE protocol interface, network queries, and relay directions.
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
public abbrev PlainAEProtocol (S0 S1 Msg : Type) : Type :=
  TwoPartyPlainProtocol AEInput AEOutput S0 S1 Msg

/-- Unauthenticated point-to-point network queries for `PlainAEProtocol`. -/
public abbrev PlainAENetQ (Msg : Type) : Type :=
  TwoPartyPlainNetQ Msg

/-- A single message-relay direction between sender `0` and receiver `1`. -/
public abbrev AERelayDir : Type :=
  TwoPartyRelayDir

/-- Relay direction from sender `0` to receiver `1`. -/
public abbrev AERelayDir.toRecv : AERelayDir :=
  TwoPartyRelayDir.toParty1

/-- Relay direction from receiver `1` to sender `0`. -/
public abbrev AERelayDir.toSender : AERelayDir :=
  TwoPartyRelayDir.toParty0

/-! ### Protocol call budgets -/

/-- Per-activation call budget for `TwoPartyPlainProtocol.toProtocol` from pointwise `ProbComp` call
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
    (P.toProtocol κ C).IsBounded (max (t0 + t1) tStep) :=
  TwoPartyPlainProtocol.toProtocol_isBounded P κ C h0 h1 hIn0 hIn1 hS0 hR0 hS1 hR1

/-- Polynomial call budget for `TwoPartyPlainProtocol.toProtocol` from polynomial `ProbComp` call
budgets on the initializer and transition samplers. -/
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
    P.toProtocol.PolyBounded (p0 + p1 + pStep) :=
  TwoPartyPlainProtocol.toProtocol_polyBounded P p0 p1 pStep h0 h1 hIn0 hIn1 hS0 hR0 hS1 hR1

/-! ### Schedule runners, acceptance game, and distinguishing environments -/

/-- Execute `sched` directly on local sender and receiver states `(s0, s1)`. -/
public abbrev runDirectSched {S0 S1 Msg : Type} (P : PlainAEProtocol S0 S1 Msg)
    (κ : ℕ) : List AERelayDir → S0 → S1 → ProbComp (S0 × S1) :=
  UC.runDirectSched P κ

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
public abbrev runHonestSched (Msg : Type) :
    List AERelayDir →
      ProbOracleComp (execSpec 2 AEInput AEOutput (RoutedNetQ 2 AEInput (PlainAENetQ Msg))
        (RoutedNetR AEOutput (Option Msg))) Unit :=
  UC.runHonestSched AEInput AEOutput Msg

/-- Replay `sched` from a locally simulated sender state `s0` against receiver `1` via the
unauthenticated network queries `step1To0` and `deliverTo1` (never contacting party `0`). -/
public abbrev runForgeSched {S0 S1 Msg : Type} (P : PlainAEProtocol S0 S1 Msg) (κ : ℕ) :
    List AERelayDir → S0 →
      ProbOracleComp (execSpec 2 AEInput AEOutput (RoutedNetQ 2 AEInput (PlainAENetQ Msg))
        (RoutedNetR AEOutput (Option Msg))) S0 :=
  UC.runVirtual0Sched P κ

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

/-- External query budget `2 * (preSched kappa).length + 2 * (postSched kappa).length + 2` for
`honestAEEnv`. -/
public theorem isExtQueryBounded_honestAEEnv (Msg : Type)
    (preSched postSched : ℕ → List AERelayDir) (msg : ℕ → List Bool) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (honestAEEnv Msg preSched postSched msg κ z)
      (2 * (preSched κ).length + 2 * (postSched κ).length + 2) := by
  dsimp only [honestAEEnv]
  have h1 := isExtQueryBounded_runHonestSched AEInput AEOutput Msg (preSched κ)
  have h2 := isExtQueryBounded_runHonestSched AEInput AEOutput Msg (postSched κ)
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
  have h1 := isExtQueryBounded_runVirtual0Sched P κ (preSched κ) s0
  refine (h1.bind fun s0' =>
    ProbOracleComp.isCostBounded_sample_bind fun ⟨_, s0''⟩ =>
      (isExtQueryBounded_runVirtual0Sched P κ (postSched κ) s0'').bind fun _ =>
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
    (isQueryBounded_runVirtual0Sched P κ hS0 hR0 (preSched κ) s0).bind fun s0' =>
      (Machine.isQueryBounded_sample (hIn0 s0')).bind fun ⟨_, s0''⟩ =>
        (isQueryBounded_runVirtual0Sched P κ hS0 hR0 (postSched κ) s0'').bind fun _ =>
          (OracleComp.IsCostBounded.query (cost := fun _ => 1)
            (Sum.inr (Sum.inl ((1 : Fin 2), AEInput.poll)))).bind
            fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by
    simp only [Nat.add_mul, Nat.one_mul]
    omega)

end Cslib.Crypto.Protocols.UC.AE
