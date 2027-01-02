/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.SyncNet
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.MultiPartyPlain.Defs

/-!
# Definitions for Plain-Model Unauthenticated-Network `fSyncNet` Impossibility

This module specializes the `(In Out : Type)`-polymorphic plain-model `n`-party impossibility
engine (`CslibFrontier/Crypto/Protocols/UC/Impossibility/MultiPartyPlain/Defs.lean`) to
`fSyncNet n rounds W` (`In := SyncNetIn W`, `Out := SyncNetOut n W`, fixed final poll
`poll := .readInbox`), defining delivery/PKI acceptance predicates (`hasDeliveredPkt`,
`hasRegisteredKey`), `SyncNetScenario`, environment wrappers, and call/query budgets supporting
`CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncNet`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.PlainSyncNetProtocol`, `PlainSyncNetNetQ`:
  `fSyncNet`-specialized plain-model `n`-party unauthenticated-network protocol interface and
  network query type.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.hasDeliveredPkt`, `hasRegisteredKey`:
  inbox delivery and public-key registration acceptance predicates on `Option (SyncNetOut n W)`.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.SyncNetScenario`,
  `SyncNetScenario.toPlain`, `SyncNetScenario.queryBound`: scenario bundle (fixed `.readInbox`
  poll), conversion to `MultiPartyPlain.PlainNetScenario`, and external query bound.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.PlainSyncNetProtocol.acceptGame`,
  `PlainSyncNetProtocol.acceptProb`, `honestEnv`, `forgeEnv`, `mitmEnv`: acceptance game/prob and
  distinguishing environments at `C = empty`.

## Main results

* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.PlainSyncNetProtocol.toProtocol_polyBounded`:
  polynomial protocol call budget.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.isExtQueryBounded_honestEnv`,
  `isExtQueryBounded_forgeEnv`, `isExtQueryBounded_mitmEnv`: external query budgets.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.isQueryBounded_forgeEnv`,
  `isQueryBounded_mitmEnv`: total call budgets (private samples plus external queries).
-/

namespace Cslib.Crypto.Protocols.UC.SyncNetImpossibility

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.MultiPartyPlain
open Cslib.Probability
open scoped NNReal

/-! ### Plain-model `n`-party unauthenticated-network protocol for `fSyncNet` -/

/-- Plain-model `n`-party protocol over an unauthenticated point-to-point network matching the
`(SyncNetIn W, SyncNetOut n W)` party-port interface. -/
public abbrev PlainSyncNetProtocol (n : ℕ) (W S Msg : Type) : Type :=
  PlainNetProtocol n (SyncNetIn W) (SyncNetOut n W) S Msg

/-- Unauthenticated point-to-point network queries for `PlainSyncNetProtocol`. -/
public abbrev PlainSyncNetNetQ (n : ℕ) (Msg : Type) : Type :=
  PlainNetQ n Msg

/-- Sequentially sample independent local states for every party index in `ps`, storing them into
`st`. -/
public abbrev initMap {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (κ : ℕ) : List (Fin n) → (Fin n → Option S) → ProbComp (Fin n → Option S) :=
  MultiPartyPlain.initMap P κ

/-- Evaluating `initMap` when every party initializes purely to `s0` replaces each `i` in `l`
with `some s0` and preserves all other entries of `st`. -/
public theorem initMap_pure_eq {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (κ : ℕ) (s₀ : S) (hP : ∀ i, P.init κ i = pure s₀) (l : List (Fin n)) (st : Fin n → Option S)
    {α : Type} (k : (Fin n → Option S) → ProbComp α) :
    (initMap P κ l st >>= k).eval = (k (fun i => if i ∈ l then some s₀ else st i)).eval :=
  MultiPartyPlain.initMap_pure_eq P κ s₀ hP l st k

/-- UC protocol wrapper for `P : PlainSyncNetProtocol n W S Msg`. -/
public abbrev PlainSyncNetProtocol.toProtocol {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) :
    Protocol n (SyncNetIn W) (SyncNetOut n W) (PlainSyncNetNetQ n Msg) (Option Msg) :=
  PlainNetProtocol.toProtocol P

/-- Polynomial call budget for `PlainSyncNetProtocol.toProtocol` from polynomial `ProbComp` call
budgets on the initializer and transition samplers. -/
public theorem PlainSyncNetProtocol.toProtocol_polyBounded {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (pInit pStep : Polynomial ℕ)
    (hInit : ∀ κ i, (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hIn : ∀ κ i x s, (P.onInput κ i x s).IsQueryBounded (pStep.eval κ))
    (hS : ∀ κ src dst s, (P.send κ src dst s).IsQueryBounded (pStep.eval κ))
    (hR : ∀ κ dst src m s, (P.recv κ dst src m s).IsQueryBounded (pStep.eval κ)) :
    P.toProtocol.PolyBounded (Polynomial.C n * pInit + pStep) :=
  PlainNetProtocol.toProtocol_polyBounded P pInit pStep hInit hIn hS hR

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

/-- Embed a `SyncNetScenario` into `MultiPartyPlain.PlainNetScenario` with `poll := .readInbox`. -/
@[expose] public def SyncNetScenario.toPlain {n : ℕ} {W : Type} (sc : SyncNetScenario n W) :
    PlainNetScenario n (SyncNetIn W) (SyncNetOut n W) where
  preSched := sc.preSched
  inputs := sc.inputs
  postSched := sc.postSched
  target := sc.target
  poll := .readInbox
  pred := sc.pred

/-- Sufficient external query bound for running a single `SyncNetScenario` session. -/
@[expose] public def SyncNetScenario.queryBound {n : ℕ} {W : Type}
    (sc : SyncNetScenario n W) : ℕ :=
  sc.toPlain.queryBound

/-- Execute a directed relay schedule directly on local party state map `st`. -/
public abbrev runDirectSched {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) :
    List (Fin n × Fin n) → (Fin n → Option S) → ProbComp (Fin n → Option S) :=
  MultiPartyPlain.runDirectSched P κ

/-- Execute a sequence of party inputs directly on local party state map `st`. -/
public abbrev runDirectInputs {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) :
    List (Fin n × SyncNetIn W) → (Fin n → Option S) → ProbComp (Fin n → Option S) :=
  MultiPartyPlain.runDirectInputs P κ

/-- Direct honest execution game of `P` on scenario `sc`. -/
@[expose] public noncomputable def PlainSyncNetProtocol.acceptGame {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (sc : SyncNetScenario n W) : Game :=
  PlainNetProtocol.acceptGame P κ sc.toPlain

/-- Acceptance probability of an honest execution of `P` on scenario `sc`. -/
@[expose] public noncomputable def PlainSyncNetProtocol.acceptProb {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (sc : SyncNetScenario n W) : ℝ≥0 :=
  PlainNetProtocol.acceptProb P κ sc.toPlain

/-- Passively relay `sched` between honest parties through the dummy adversary. -/
public abbrev runHonestSched {n : ℕ} {W : Type} (Msg : Type) :
    List (Fin n × Fin n) →
      ProbOracleComp (execSpec n (SyncNetIn W) (SyncNetOut n W)
        (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
        (RoutedNetR (SyncNetOut n W) (Option Msg))) Unit :=
  MultiPartyPlain.runHonestSched Msg

/-- Deliver `ops` directly to the corresponding honest parties. -/
public abbrev runHonestInputs {n : ℕ} {W : Type} (Msg : Type) :
    List (Fin n × SyncNetIn W) →
      ProbOracleComp (execSpec n (SyncNetIn W) (SyncNetOut n W)
        (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
        (RoutedNetR (SyncNetOut n W) (Option Msg))) Unit :=
  MultiPartyPlain.runHonestInputs Msg

/-- Honest passive-relay environment at `C = empty` executing scenario `sc kappa`. -/
@[expose] public def honestEnv {n : ℕ} {W : Type} (Msg : Type) (sc : ℕ → SyncNetScenario n W) :
    Environment n (SyncNetIn W) (SyncNetOut n W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)) :=
  MultiPartyPlain.honestEnv Msg fun κ => (sc κ).toPlain

/-- Replay `sched` with only party `active` routed through the protocol oracle and all other
parties `p != active` simulated locally in `loc`. -/
public abbrev runForgeSched {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (κ : ℕ) (active : Fin n) : List (Fin n × Fin n) → (Fin n → Option S) →
      ProbOracleComp (execSpec n (SyncNetIn W) (SyncNetOut n W)
        (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
        (RoutedNetR (SyncNetOut n W) (Option Msg))) (Fin n → Option S) :=
  MultiPartyPlain.runForgeSched P κ active

/-- Replay `ops` with only party `active` queried via `queryParty` and all other parties simulated
locally in `loc`. -/
public abbrev runForgeInputs {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (κ : ℕ) (active : Fin n) :
    List (Fin n × SyncNetIn W) → (Fin n → Option S) →
      ProbOracleComp (execSpec n (SyncNetIn W) (SyncNetOut n W)
        (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
        (RoutedNetR (SyncNetOut n W) (Option Msg))) (Fin n → Option S) :=
  MultiPartyPlain.runForgeInputs P κ active

/-- Run a complete single-active-party session for scenario `sc`. -/
@[expose] public def runForgeSession {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (κ : ℕ) (active : Fin n) (sc : SyncNetScenario n W) :
      ProbOracleComp (execSpec n (SyncNetIn W) (SyncNetOut n W)
        (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
        (RoutedNetR (SyncNetOut n W) (Option Msg))) Bool :=
  MultiPartyPlain.runForgeSession P κ active sc.toPlain

/-- Active impersonation environment at `C = empty`: keeps only `(sc kappa).target` active in the
real execution and simulates every other party locally (never activating any peer). -/
@[expose] public def forgeEnv {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (sc : ℕ → SyncNetScenario n W) :
    Environment n (SyncNetIn W) (SyncNetOut n W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)) :=
  MultiPartyPlain.forgeEnv P fun κ => (sc κ).toPlain

/-- Two-session active MITM environment at `C = empty`: runs Session A with only `sender` active
on `scA kappa`, runs Session B with only `target` active on `scB kappa`, and outputs `okA && okB`.
When `sender != target`, the two honest parties are disjoint. -/
@[expose] public def mitmEnv {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (sender target : Fin n) (scA scB : ℕ → SyncNetScenario n W) :
    Environment n (SyncNetIn W) (SyncNetOut n W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)) :=
  MultiPartyPlain.mitmEnv P sender target (fun κ => (scA κ).toPlain) (fun κ => (scB κ).toPlain)

/-! ### External and total query budgets -/

/-- External query budget `(sc kappa).queryBound` for `honestEnv`. -/
public theorem isExtQueryBounded_honestEnv {n : ℕ} {W : Type} (Msg : Type)
    (sc : ℕ → SyncNetScenario n W) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (honestEnv Msg sc κ z) (sc κ).queryBound :=
  MultiPartyPlain.isExtQueryBounded_honestEnv Msg (fun κ => (sc κ).toPlain) κ z

/-- External query budget `(sc kappa).queryBound` for `forgeEnv` (independent of `P`'s internal
coin counts). -/
public theorem isExtQueryBounded_forgeEnv {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (sc : ℕ → SyncNetScenario n W) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (forgeEnv P sc κ z) (sc κ).queryBound :=
  MultiPartyPlain.isExtQueryBounded_forgeEnv P (fun κ => (sc κ).toPlain) κ z

/-- External query budget `(scA kappa).queryBound + (scB kappa).queryBound` for `mitmEnv`
(independent of `P`'s internal coin counts). -/
public theorem isExtQueryBounded_mitmEnv {n : ℕ} {W S Msg : Type}
    (P : PlainSyncNetProtocol n W S Msg) (sender target : Fin n)
    (scA scB : ℕ → SyncNetScenario n W) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (mitmEnv P sender target scA scB κ z)
      ((scA κ).queryBound + (scB κ).queryBound) :=
  MultiPartyPlain.isExtQueryBounded_mitmEnv P sender target
    (fun κ => (scA κ).toPlain) (fun κ => (scB κ).toPlain) κ z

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
  (MultiPartyPlain.isQueryBounded_forgeEnv P (fun κ => (sc κ).toPlain) κ z
    (fun i _ => hInit i) (SessionStepBounded.of_forall hIn hS hR)).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_right tInit (Nat.sub_le n 1)) _)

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
  (MultiPartyPlain.isQueryBounded_mitmEnv P sender target
    (fun κ => (scA κ).toPlain) (fun κ => (scB κ).toPlain) κ z
    (fun i _ => hInit i) (fun i _ => hInit i)
    (SessionStepBounded.of_forall hIn hS hR) (SessionStepBounded.of_forall hIn hS hR)).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right tInit (Nat.sub_le n 1))) _)

end Cslib.Crypto.Protocols.UC.SyncNetImpossibility
