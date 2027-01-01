/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.Attestation
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.TwoPartyPlain
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Definitions for Plain-Model Unauthenticated-Network Attestation Impossibility

This module specializes the shared plain-model two-party unauthenticated-network protocol stack
(`CslibFrontier.Crypto.Protocols.UC.Impossibility.TwoPartyPlain`) to the
`(AttestInput, AttestOutput)` interface (`PlainAttestProtocol`, `PlainAttestNetQ`,
`AttestRelayDir`), and defines the phased attestation computations (`keyGenPrefixComp`,
`attestTailComp`), honest completeness and forgery games (`acceptGame`, `acceptProb`, `forgeGame`,
`forgeProb`), distinguishing environments (`honestAttestEnv`, `forgeAttestEnv`), and environment
call budgets supporting `CslibFrontier.Crypto.Protocols.UC.Impossibility.Attestation`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Attestation.PlainAttestProtocol`, `PlainAttestNetQ`,
  `AttestRelayDir`: plain-model unauthenticated-network two-party attestation protocol interface,
  network queries, and message-relay directions.
* `Cslib.Crypto.Protocols.UC.Attestation.runDirectSchedTrace`, `keyGenPrefixComp`,
  `attestTailComp`, `runHonestSchedTrace`, `runForgeSched`: phased protocol decompositions and
  schedule-runner specializations.
* `Cslib.Crypto.Protocols.UC.Attestation.PlainAttestProtocol.acceptGame`,
  `PlainAttestProtocol.acceptProb`, `PlainAttestProtocol.forgeGame`,
  `PlainAttestProtocol.forgeProb`: honest attestation completeness and post-keyGen forgery games.
* `Cslib.Crypto.Protocols.UC.Attestation.honestAttestEnv`, `forgeAttestEnv`: passive honest
  environment and active unauthenticated-network forgery/MITM environment at `C = empty`.

## Main results

* `Cslib.Crypto.Protocols.UC.Attestation.isExtQueryBounded_honestAttestEnv`,
  `isExtQueryBounded_forgeAttestEnv`: external query budgets
  `2 * |keyGen| + 2 * |attest| + 2 * |verify| + 7` and `2 * |keyGen| + |attest| + |verify| + 4`.
* `Cslib.Crypto.Protocols.UC.Attestation.isQueryBounded_forgeAttestEnv`: total call budget
  (private samples plus external queries) for `forgeAttestEnv`, requiring `send0`/`recv0` budgets
  only when the corresponding relay direction appears in `attestSched ++ verifySched`.
-/

namespace Cslib.Crypto.Protocols.UC.Attestation

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

/-! ### Plain-model two-party unauthenticated-network attestation protocol -/

/-- Plain-model two-party attestation protocol over an unauthenticated point-to-point network,
with independent per-party initializers `init0` (platform `0`) and `init1` (verifier `1`) and no
trusted hardware, PKI, or CRS setup. -/
public abbrev PlainAttestProtocol (S0 S1 Msg : Type) : Type :=
  TwoPartyPlainProtocol AttestInput AttestOutput S0 S1 Msg

/-- Unauthenticated point-to-point network queries for `PlainAttestProtocol`. -/
public abbrev PlainAttestNetQ (Msg : Type) : Type :=
  TwoPartyPlainNetQ Msg

/-- A single message-relay direction between platform `0` and verifier `1`. -/
public abbrev AttestRelayDir : Type :=
  TwoPartyRelayDir

/-- Relay direction from platform `0` to verifier `1`. -/
public abbrev AttestRelayDir.toVerifier : AttestRelayDir :=
  TwoPartyRelayDir.toParty1

/-- Relay direction from verifier `1` to platform `0`. -/
public abbrev AttestRelayDir.toHost : AttestRelayDir :=
  TwoPartyRelayDir.toParty0

/-! ### Schedule runners, phased games, and distinguishing environments -/

/-- Execute `sched` directly on local platform and verifier states `(s0, s1)`, recording the
ordered list of optional network messages observed along the schedule. -/
public abbrev runDirectSchedTrace {S0 S1 Msg : Type} (P : PlainAttestProtocol S0 S1 Msg)
    (κ : ℕ) : List AttestRelayDir → S0 → S1 → ProbComp (List (Option Msg) × S0 × S1) :=
  UC.runDirectSchedTrace P κ

/-- Direct key-provisioning prefix: initialize `(s0, s1)` independently, trigger `keyGen` on
platform `0`, run `keyGenSched` recording its public transcript `tau`, and poll `pollParams`. -/
@[expose] public def keyGenPrefixComp {S0 S1 Msg : Type} (P : PlainAttestProtocol S0 S1 Msg)
    (κ : ℕ) (keyGenSched : List AttestRelayDir) :
    ProbComp (List (Option Msg) × Option AttestOutput × S0 × S1) := do
  let s0 ← P.init0 κ
  let s1 ← P.init1 κ
  let (_, s0) ← P.onInput0 κ .keyGen s0
  let (τ, s0, s1) ← runDirectSchedTrace P κ keyGenSched s0 s1
  let (rParams, s0) ← P.onInput0 κ .pollParams s0
  pure (τ, rParams, s0, s1)

/-- Post-`pollParams` attestation and verification tail executed on local states `(s0, s1)` under
registered public parameters `(pk, hk)`. -/
@[expose] public def attestTailComp {S0 S1 Msg : Type} (P : PlainAttestProtocol S0 S1 Msg)
    (κ : ℕ) (attestSched verifySched : List AttestRelayDir)
    (eid prog inp out pk hk : List Bool) (s0 : S0) (s1 : S1) : ProbComp Bool := do
  let (_, s0) ← P.onInput0 κ (.install eid prog) s0
  let (_, s0) ← P.onInput0 κ (.attest eid inp out) s0
  let (s0, s1) ← UC.runDirectSched P κ attestSched s0 s1
  let (rQuote, s0) ← P.onInput0 κ .pollQuote s0
  match rQuote with
  | some (.quote sig) =>
    let stmt : QuoteClaim := { eid := eid, prog := prog, inp := inp, out := out }
    let (_, s1) ← P.onInput1 κ (.verify pk hk stmt sig) s1
    let (_, s1) ← UC.runDirectSched P κ verifySched s0 s1
    let (rVer, _) ← P.onInput1 κ .pollVerify s1
    pure (decide (rVer = some (.verified true)))
  | _ => pure false

/-- Honest attestation completeness game: run `keyGenPrefixComp`, require `some (.params pk hk)`,
and run `attestTailComp` on the resulting real `(s0, s1)`. -/
@[expose] public noncomputable def PlainAttestProtocol.acceptGame {S0 S1 Msg : Type}
    (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched attestSched verifySched : List AttestRelayDir)
    (eid prog inp out : List Bool) : Game :=
  ProbComp.eval do
    let (_, rParams, s0, s1) ← keyGenPrefixComp P κ keyGenSched
    match rParams with
    | some (.params pk hk) =>
      attestTailComp P κ attestSched verifySched eid prog inp out pk hk s0 s1
    | _ => pure false

/-- Honest attestation acceptance probability along `(keyGenSched, attestSched, verifySched)`. -/
@[expose] public noncomputable def PlainAttestProtocol.acceptProb {S0 S1 Msg : Type}
    (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched attestSched verifySched : List AttestRelayDir)
    (eid prog inp out : List Bool) : ℝ≥0 :=
  Game.succProbability
    (P.acceptGame κ keyGenSched attestSched verifySched eid prog inp out)

/-- Post-`keyGen` forgery/MITM game parameterized by a deterministic host-state reconstruction
`chooseHost tau pk hk`: runs `keyGenPrefixComp`, discards the real platform state `s0`, and runs
`attestTailComp` from `(chooseHost tau pk hk, s1)`. -/
@[expose] public noncomputable def PlainAttestProtocol.forgeGame {S0 S1 Msg : Type}
    (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched attestSched verifySched : List AttestRelayDir)
    (eid prog inp out : List Bool)
    (chooseHost : List (Option Msg) → List Bool → List Bool → S0) : Game :=
  ProbComp.eval do
    let (τ, rParams, _, s1) ← keyGenPrefixComp P κ keyGenSched
    match rParams with
    | some (.params pk hk) =>
      attestTailComp P κ attestSched verifySched eid prog inp out pk hk
        (chooseHost τ pk hk) s1
    | _ => pure false

/-- Forgery/MITM acceptance probability for a deterministic host-state chooser `chooseHost`. -/
@[expose] public noncomputable def PlainAttestProtocol.forgeProb {S0 S1 Msg : Type}
    (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ)
    (keyGenSched attestSched verifySched : List AttestRelayDir)
    (eid prog inp out : List Bool)
    (chooseHost : List (Option Msg) → List Bool → List Bool → S0) : ℝ≥0 :=
  Game.succProbability
    (P.forgeGame κ keyGenSched attestSched verifySched eid prog inp out chooseHost)

/-- Passively relay `sched` between honest platform `0` and verifier `1` through the dummy
adversary, returning the observed transcript `List (Option Msg)`. -/
public abbrev runHonestSchedTrace (Msg : Type) :
    List AttestRelayDir →
      ProbOracleComp (execSpec 2 AttestInput AttestOutput
        (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
        (RoutedNetR AttestOutput (Option Msg))) (List (Option Msg)) :=
  UC.runHonestSchedTrace AttestInput AttestOutput Msg

/-- Execute `sched` from a locally simulated platform state `s0` against real verifier `1` via the
unauthenticated network queries `deliverTo1` and `step1To0` (never contacting party `0`). -/
public abbrev runForgeSched {S0 S1 Msg : Type} (P : PlainAttestProtocol S0 S1 Msg) (κ : ℕ) :
    List AttestRelayDir → S0 →
      ProbOracleComp (execSpec 2 AttestInput AttestOutput
        (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
        (RoutedNetR AttestOutput (Option Msg))) S0 :=
  UC.runVirtual0Sched P κ

/-- Honest passive-relay attestation environment at `C = empty`: provisions `(pk, hk)` on party
`0`, installs `(eid kappa, prog kappa)`, requests and polls a quote on `(inp kappa, out kappa)`,
asks party `1` to verify `(pk, hk, stmt, sig)`, and checks for `some (.verified true)`. -/
@[expose] public def honestAttestEnv (Msg : Type)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool) :
    Environment 2 AttestInput AttestOutput
      (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
      (RoutedNetR AttestOutput (Option Msg)) :=
  fun κ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← runHonestSchedTrace Msg (keyGenSched κ)
    let rParams ← queryParty 0 .pollParams
    match rParams with
    | some (.params pk hk) =>
      let _ ← queryParty 0 (.install (eid κ) (prog κ))
      let _ ← queryParty 0 (.attest (eid κ) (inp κ) (out κ))
      UC.runHonestSched AttestInput AttestOutput Msg (attestSched κ)
      let rQuote ← queryParty 0 .pollQuote
      match rQuote with
      | some (.quote sig) =>
        let stmt : QuoteClaim := { eid := eid κ, prog := prog κ, inp := inp κ, out := out κ }
        let _ ← queryParty 1 (.verify pk hk stmt sig)
        UC.runHonestSched AttestInput AttestOutput Msg (verifySched κ)
        let rVer ← queryParty 1 .pollVerify
        pure (decide (rVer = some (.verified true)))
      | _ => pure false
    | _ => pure false

/-- Active unauthenticated-network forgery/MITM environment at `C = empty`: provisions `(pk, hk)`
on honest party `0` while passively recording `keyGenSched`'s transcript `tau`, never invokes
`install` or `attest` on real party `0`, reconstructs a local host state `chooseHost kappa tau pk
hk`, simulates platform `0` locally against real verifier `1` along `attestSched` and
`verifySched`, and checks whether verifier `1` polls `some (.verified true)`. -/
@[expose] public def forgeAttestEnv {S0 S1 Msg : Type} (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool)
    (chooseHost : ℕ → List (Option Msg) → List Bool → List Bool → S0) :
    Environment 2 AttestInput AttestOutput
      (RoutedNetQ 2 AttestInput (PlainAttestNetQ Msg))
      (RoutedNetR AttestOutput (Option Msg)) :=
  fun κ _ => do
    let _ ← queryParty 0 .keyGen
    let τ ← runHonestSchedTrace Msg (keyGenSched κ)
    let rParams ← queryParty 0 .pollParams
    match rParams with
    | some (.params pk hk) =>
      let s0 := chooseHost κ τ pk hk
      let (_, s0) ← ProbOracleComp.sample (P.onInput0 κ (.install (eid κ) (prog κ)) s0)
      let (_, s0) ← ProbOracleComp.sample (P.onInput0 κ (.attest (eid κ) (inp κ) (out κ)) s0)
      let s0 ← runForgeSched P κ (attestSched κ) s0
      let (rQuote, s0) ← ProbOracleComp.sample (P.onInput0 κ .pollQuote s0)
      match rQuote with
      | some (.quote sig) =>
        let stmt : QuoteClaim := { eid := eid κ, prog := prog κ, inp := inp κ, out := out κ }
        let _ ← queryParty 1 (.verify pk hk stmt sig)
        let _ ← runForgeSched P κ (verifySched κ) s0
        let rVer ← queryParty 1 .pollVerify
        pure (decide (rVer = some (.verified true)))
      | _ => pure false
    | _ => pure false

/-! ### External and total query budgets -/

/-- External query budget `2 * |keyGen| + 2 * |attest| + 2 * |verify| + 7` for
`honestAttestEnv`. -/
public theorem isExtQueryBounded_honestAttestEnv (Msg : Type)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded
      (honestAttestEnv Msg keyGenSched attestSched verifySched eid prog inp out κ z)
      (2 * (keyGenSched κ).length + 2 * (attestSched κ).length +
        2 * (verifySched κ).length + 7) := by
  dsimp only [honestAttestEnv]
  refine (ProbOracleComp.isCostBounded_query_bind
    (n := 2 * (keyGenSched κ).length + (2 * (attestSched κ).length +
      2 * (verifySched κ).length + 6)) fun _ =>
    (isExtQueryBounded_runHonestSchedTrace AttestInput AttestOutput Msg (keyGenSched κ)).bind
      (m := 2 * (attestSched κ).length + 2 * (verifySched κ).length + 6) fun _ =>
      ProbOracleComp.isCostBounded_query_bind
        (n := 2 * (attestSched κ).length + 2 * (verifySched κ).length + 5) fun rParams => ?_).mono
    (by omega)
  cases rParams with
  | none => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  | some o =>
    cases o with
    | params pk hk =>
      refine (ProbOracleComp.isCostBounded_query_bind
        (n := 2 * (attestSched κ).length + 2 * (verifySched κ).length + 4) fun _ =>
        ProbOracleComp.isCostBounded_query_bind
          (n := 2 * (attestSched κ).length + 2 * (verifySched κ).length + 3) fun _ =>
          (isExtQueryBounded_runHonestSched AttestInput AttestOutput Msg (attestSched κ)).bind
            (m := 2 * (verifySched κ).length + 3) fun _ =>
            ProbOracleComp.isCostBounded_query_bind
              (n := 2 * (verifySched κ).length + 2) fun rQuote => ?_).mono (by omega)
      cases rQuote with
      | none => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
      | some o' =>
        cases o' with
        | quote sig =>
          exact (ProbOracleComp.isCostBounded_query_bind
            (n := 2 * (verifySched κ).length + 1) fun _ =>
            (isExtQueryBounded_runHonestSched AttestInput AttestOutput Msg (verifySched κ)).bind
              (m := 1) fun _ =>
              ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
                OracleComp.IsCostBounded.pure _ 0).mono (by omega)
        | _ => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
    | _ => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)

/-- External query budget `2 * |keyGen| + |attest| + |verify| + 4` for `forgeAttestEnv`
(independent of `P`'s internal coin counts and of `chooseHost`). -/
public theorem isExtQueryBounded_forgeAttestEnv {S0 S1 Msg : Type}
    (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool)
    (chooseHost : ℕ → List (Option Msg) → List Bool → List Bool → S0)
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded
      (forgeAttestEnv P keyGenSched attestSched verifySched eid prog inp out chooseHost κ z)
      (2 * (keyGenSched κ).length + (attestSched κ).length + (verifySched κ).length + 4) := by
  dsimp only [forgeAttestEnv]
  refine (ProbOracleComp.isCostBounded_query_bind
    (n := 2 * (keyGenSched κ).length + ((attestSched κ).length + (verifySched κ).length + 3))
      fun _ =>
    (isExtQueryBounded_runHonestSchedTrace AttestInput AttestOutput Msg (keyGenSched κ)).bind
      (m := (attestSched κ).length + (verifySched κ).length + 3) fun _ =>
      ProbOracleComp.isCostBounded_query_bind
        (n := (attestSched κ).length + (verifySched κ).length + 2) fun rParams => ?_).mono
    (by omega)
  cases rParams with
  | none => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  | some o =>
    cases o with
    | params pk hk =>
      refine ProbOracleComp.isCostBounded_sample_bind fun ⟨_, s0⟩ =>
        ProbOracleComp.isCostBounded_sample_bind fun ⟨_, s0⟩ =>
          ((isExtQueryBounded_runVirtual0Sched P κ (attestSched κ) s0).bind
            (m := (verifySched κ).length + 2) fun s0 =>
            ProbOracleComp.isCostBounded_sample_bind fun ⟨rQuote, s0⟩ => ?_).mono (by omega)
      cases rQuote with
      | none => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
      | some o' =>
        cases o' with
        | quote sig =>
          exact (ProbOracleComp.isCostBounded_query_bind
            (n := (verifySched κ).length + 1) fun _ =>
            (isExtQueryBounded_runVirtual0Sched P κ (verifySched κ) s0).bind (m := 1) fun _ =>
              ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
                OracleComp.IsCostBounded.pure _ 0).mono (by omega)
        | _ => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
    | _ => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)

/-- Total call budget (private samples plus external queries) for `forgeAttestEnv`, charging
`P.onInput0` for `install`/`attest`/`pollQuote` and requiring `send0`/`recv0` budgets only when
the corresponding direction appears in `attestSched kappa ++ verifySched kappa`. -/
public theorem isQueryBounded_forgeAttestEnv {S0 S1 Msg : Type}
    (P : PlainAttestProtocol S0 S1 Msg)
    (keyGenSched attestSched verifySched : ℕ → List AttestRelayDir)
    (eid prog inp out : ℕ → List Bool)
    (chooseHost : ℕ → List (Option Msg) → List Bool → List Bool → S0)
    (κ : ℕ) (z : List Bool) {tStep : ℕ}
    (hInst : ∀ s, (P.onInput0 κ (.install (eid κ) (prog κ)) s).IsQueryBounded tStep)
    (hAtt : ∀ s, (P.onInput0 κ (.attest (eid κ) (inp κ) (out κ)) s).IsQueryBounded tStep)
    (hPollQ : ∀ s, (P.onInput0 κ .pollQuote s).IsQueryBounded tStep)
    (hS0 : .toVerifier ∈ attestSched κ ++ verifySched κ →
      ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : .toHost ∈ attestSched κ ++ verifySched κ →
      ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep) :
    OracleComp.IsQueryBounded
      (forgeAttestEnv P keyGenSched attestSched verifySched eid prog inp out chooseHost κ z)
      (2 * (keyGenSched κ).length + 4 + 3 * tStep +
        ((attestSched κ).length + (verifySched κ).length) * (tStep + 1)) := by
  let aN := (attestSched κ).length * (tStep + 1)
  let vN := (verifySched κ).length * (tStep + 1)
  let tailN := tStep + (tStep + (aN + (tStep + (vN + 2))))
  have htot : 1 + (2 * (keyGenSched κ).length + (1 + tailN)) ≤
      2 * (keyGenSched κ).length + 4 + 3 * tStep +
        ((attestSched κ).length + (verifySched κ).length) * (tStep + 1) := by
    dsimp only [tailN, aN, vN]
    rw [Nat.add_mul]
    omega
  dsimp only [forgeAttestEnv]
  refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1)
    (Sum.inr (Sum.inl ((0 : Fin 2), AttestInput.keyGen)))).bind
      (m := 2 * (keyGenSched κ).length + (1 + tailN)) fun _ =>
    (isQueryBounded_runHonestSchedTrace AttestInput AttestOutput Msg (keyGenSched κ)).bind
      (m := 1 + tailN) fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1)
        (Sum.inr (Sum.inl ((0 : Fin 2), AttestInput.pollParams)))).bind
          (m := tailN) fun rParams => ?_).mono htot
  rcases rParams with _ | o
  · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  · cases o with
    | params pk hk =>
      refine (Machine.isQueryBounded_sample (hInst _)).bind
        (m := tStep + (aN + (tStep + (vN + 2)))) fun ⟨_, s0⟩ =>
        (Machine.isQueryBounded_sample (hAtt s0)).bind (m := aN + (tStep + (vN + 2)))
          fun ⟨_, s0⟩ =>
          (isQueryBounded_runVirtual0Sched_of_mem P κ (attestSched κ)
            (fun h => hS0 (List.mem_append_left _ h))
            (fun h => hR0 (List.mem_append_left _ h)) s0).bind
            (m := tStep + (vN + 2)) fun s0 =>
            (Machine.isQueryBounded_sample (hPollQ s0)).bind (m := vN + 2) fun ⟨rQuote, s0⟩ => ?_
      rcases rQuote with _ | o'
      · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
      · cases o' with
        | quote sig =>
          exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1)
            (Sum.inr (Sum.inl ((1 : Fin 2), AttestInput.verify pk hk
              { eid := eid κ, prog := prog κ, inp := inp κ, out := out κ } sig)))).bind
              (m := vN + 1) fun _ =>
            (isQueryBounded_runVirtual0Sched_of_mem P κ (verifySched κ)
              (fun h => hS0 (List.mem_append_right _ h))
              (fun h => hR0 (List.mem_append_right _ h)) s0).bind (m := 1) fun _ =>
              (OracleComp.IsCostBounded.query (cost := fun _ => 1)
                (Sum.inr (Sum.inl ((1 : Fin 2), AttestInput.pollVerify)))).bind (m := 0) fun _ =>
                OracleComp.IsCostBounded.pure _ 0).mono (by omega)
        | _ => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
    | _ => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)

end Cslib.Crypto.Protocols.UC.Attestation
