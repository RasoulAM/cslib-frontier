/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.SyncSig
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Vector

/-!
# Definitions for Plain-Model Unauthenticated-Network `fsyncSig` Impossibility

This module defines the plain-model `n`-party unauthenticated-network protocol interface
`PlainSyncSigProtocol`, its UC wrapper `PlainSyncSigProtocol.toProtocol` (independent per-party
initialization over `Vector S n` with `O(1)` indexed state updates and no `Function.update`
closure chaining, stateless unauthenticated point-to-point network, honest party outputs never
overwritten), schedule runners (`runDirectSched`, `runHonestSched`, `runForgeSched`), honest
delivery game (`acceptGame`, `acceptProb`), distinguishing environments (`honestSyncSigEnv`,
`forgeSyncSigEnv`, `mitmSyncSigEnv`), and call/query budgets supporting
`CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncSig.SyncSig`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SyncSig.PlainSyncSigProtocol`, `PlainSyncSigNetQ`,
  `SyncSigSchedStep`: plain-model `n`-party unauthenticated-network protocol interface, network
  queries, and passive schedule actions.
* `Cslib.Crypto.Protocols.UC.SyncSig.PlainSyncSigProtocol.toProtocol`: UC protocol wrapper with
  independent per-party initialization and `Vector S n` state.
* `Cslib.Crypto.Protocols.UC.SyncSig.hasInboxMsg`, `initShadow`, `runDirectSched`,
  `runHonestSched`, `runForgeSched`, `activatePeersRound0`: inbox acceptance predicate, shadow
  peer initializer, and direct/passive/impersonating schedule runners.
* `Cslib.Crypto.Protocols.UC.SyncSig.PlainSyncSigProtocol.acceptGame`,
  `PlainSyncSigProtocol.acceptProb`: honest execution game and delivery probability at `recv`.
* `Cslib.Crypto.Protocols.UC.SyncSig.honestSyncSigEnv`, `forgeSyncSigEnv`, `mitmSyncSigEnv`:
  passive honest, active peer-impersonation, and active MITM message-substitution environments.

## Main results

* `Cslib.Crypto.Protocols.UC.SyncSig.PlainSyncSigProtocol.toProtocol_isBounded`,
  `PlainSyncSigProtocol.toProtocol_polyBounded`: per-activation and polynomial protocol call
  budgets.
* `Cslib.Crypto.Protocols.UC.SyncSig.isExtQueryBounded_honestSyncSigEnv`,
  `isExtQueryBounded_forgeSyncSigEnv`, `isExtQueryBounded_mitmSyncSigEnv`: external query budgets.
* `Cslib.Crypto.Protocols.UC.SyncSig.isQueryBounded_forgeSyncSigEnv`,
  `isQueryBounded_mitmSyncSigEnv`: total call budgets (private coins plus external queries)
  requiring per-party bounds only on simulated peers `i != recv`.
-/

namespace Cslib.Crypto.Protocols.UC.SyncSig

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Plain-model `n`-party unauthenticated-network protocol -/

/-- Plain-model `n`-party protocol matching the `(SyncSigIn n M, SyncSigOut n M)` party interface
over an unauthenticated point-to-point network, with independent per-party initializers `init` and
no PKI, CRS, or shared setup. -/
public structure PlainSyncSigProtocol (n : ℕ) (M S Msg : Type) : Type where
  /-- Independent initialization sampler for party `i : Fin n`. -/
  init : ℕ → Fin n → ProbComp S
  /-- Party-port transition of party `i : Fin n` on input `SyncSigIn n M`. -/
  onInput : ℕ → Fin n → SyncSigIn n M → S → ProbComp (Option (SyncSigOut n M) × S)
  /-- Outgoing network-message step of party `src` addressed to `dst`. -/
  send : ℕ → Fin n → Fin n → S → ProbComp (Option Msg × S)
  /-- Incoming network-message step of party `dst` receiving `msg` allegedly from `src`. -/
  recv : ℕ → Fin n → Fin n → Msg → S → ProbComp S

/-- Unauthenticated point-to-point network queries for `PlainSyncSigProtocol`: the adversary may
pull outgoing messages from any directed link `(src, dst)` and deliver arbitrary spoofed messages
to `dst` claiming origin `src`. -/
public inductive PlainSyncSigNetQ (n : ℕ) (Msg : Type) : Type
  | step (src dst : Fin n)
  | deliver (src dst : Fin n) (msg : Msg)
  deriving DecidableEq, Repr

/-- A single step of a multi-party protocol schedule: either a local party input `(i, x)` or a
passive point-to-point network relay from `src` to `dst`. -/
public inductive SyncSigSchedStep (n : ℕ) (M : Type) : Type
  | partyInput (i : Fin n) (x : SyncSigIn n M)
  | relay (src dst : Fin n)
  deriving DecidableEq

/-- UC protocol wrapper for `P : PlainSyncSigProtocol n M S Msg` over an unauthenticated network
with independent per-party initialization and `Vector S n` state (`O(1)` indexed access/update,
no `Function.update` closure chaining). Party inputs delegate directly to `P.onInput` without
overwriting honest outputs. -/
@[expose] public def PlainSyncSigProtocol.toProtocol {n : ℕ} {M S Msg : Type}
    (P : PlainSyncSigProtocol n M S Msg) :
    Protocol n (SyncSigIn n M) (SyncSigOut n M) (PlainSyncSigNetQ n Msg) (Option Msg) :=
  fun κ _ =>
    { State := Vector S n
      init := Vector.ofFn <$> OracleComp.pi (P.init κ)
      handle := fun q st =>
        match q with
        | .inl (i, x) =>
          ProbOracleComp.sample do
            let (o, s') ← P.onInput κ i x st[i]
            pure (o, st.set i s')
        | .inr (.step src dst) =>
          ProbOracleComp.sample do
            let (m?, s') ← P.send κ src dst st[src]
            pure (m?, st.set src s')
        | .inr (.deliver src dst m) =>
          ProbOracleComp.sample do
            let s' ← P.recv κ dst src m st[dst]
            pure (none, st.set dst s') }

/-! ### Protocol call budgets -/

/-- Per-activation call budget for `PlainSyncSigProtocol.toProtocol` from pointwise `ProbComp`
call budgets on the initializer and transition samplers. -/
public theorem PlainSyncSigProtocol.toProtocol_isBounded {n : ℕ} {M S Msg : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (C : Finset (Fin n)) {tInit tStep : ℕ}
    (hInit : ∀ i, (P.init κ i).IsQueryBounded tInit)
    (hIn : ∀ i x s, (P.onInput κ i x s).IsQueryBounded tStep)
    (hSend : ∀ src dst s, (P.send κ src dst s).IsQueryBounded tStep)
    (hRecv : ∀ dst src m s, (P.recv κ dst src m s).IsQueryBounded tStep) :
    (P.toProtocol κ C).IsBounded (max (n * tInit) tStep) := by
  refine ⟨?_, fun q st => ?_⟩
  · have hpi := OracleComp.isCostBounded_pi hInit
    exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr hpi).mono (le_max_left _ _)
  · dsimp only [PlainSyncSigProtocol.toProtocol] at st ⊢
    rcases q with ⟨i, x⟩ | nq
    · exact (Machine.isQueryBounded_sample (hIn i x st[i]).bind_pure).mono (le_max_right _ _)
    · cases nq with
      | step src dst =>
        exact (Machine.isQueryBounded_sample (hSend src dst st[src]).bind_pure).mono
          (le_max_right _ _)
      | deliver src dst m =>
        exact (Machine.isQueryBounded_sample (hRecv dst src m st[dst]).bind_pure).mono
          (le_max_right _ _)

/-- Polynomial call budget for `PlainSyncSigProtocol.toProtocol` from polynomial `ProbComp` call
budgets on the initializer and transition samplers. -/
public theorem PlainSyncSigProtocol.toProtocol_polyBounded {n : ℕ} {M S Msg : Type}
    (P : PlainSyncSigProtocol n M S Msg) (pInit pStep : Polynomial ℕ)
    (hInit : ∀ κ i, (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hIn : ∀ κ i x s, (P.onInput κ i x s).IsQueryBounded (pStep.eval κ))
    (hSend : ∀ κ src dst s, (P.send κ src dst s).IsQueryBounded (pStep.eval κ))
    (hRecv : ∀ κ dst src m s, (P.recv κ dst src m s).IsQueryBounded (pStep.eval κ)) :
    P.toProtocol.PolyBounded (Polynomial.C n * pInit + pStep) := fun κ C =>
  (P.toProtocol_isBounded κ C (hInit κ) (hIn κ) (hSend κ) (hRecv κ)).mono <| by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    omega

/-! ### Acceptance predicate, shadow initialization, schedule runners, and environments -/

/-- Output predicate checking whether `out` is a `SyncSigOut.inbox` containing at least one
signature chain with payload `m`. -/
@[expose] public def hasInboxMsg {n : ℕ} {M : Type} [DecidableEq M] (m : M) :
    Option (SyncSigOut n M) → Bool
  | some (.inbox _ chains) => decide (∃ ch ∈ chains, ch.msg = m)
  | _ => false

/-- Independently initialize local shadow states for all peers `i != recv` (placing `none` at
`recv`, without invoking `P.init kappa recv`). -/
@[expose] public def initShadow {n : ℕ} {M S Msg : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (recv : Fin n) :
    ProbComp (Vector (Option S) n) :=
  Vector.ofFn <$> OracleComp.pi fun i => if i = recv then pure none else some <$> P.init κ i

/-- Execute `sched` directly on the joint `Vector S n` party state. -/
@[expose] public def runDirectSched {n : ℕ} {M S Msg : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) :
    List (SyncSigSchedStep n M) → Vector S n → ProbComp (Vector S n)
  | [], st => pure st
  | .partyInput i x :: rest, st => do
    let (_, s') ← P.onInput κ i x st[i]
    runDirectSched P κ rest (st.set i s')
  | .relay src dst :: rest, st => do
    let (m?, s') ← P.send κ src dst st[src]
    let st1 := st.set src s'
    match m? with
    | some m =>
      let sDst' ← P.recv κ dst src m st1[dst]
      runDirectSched P κ rest (st1.set dst sDst')
    | none => runDirectSched P κ rest st1

/-- Honest execution game: initialize all `n` parties independently, execute `sched`, query
`recv` with `SyncSigIn.readInbox`, and check `hasInboxMsg m`. -/
@[expose] public noncomputable def PlainSyncSigProtocol.acceptGame {n : ℕ} {M S Msg : Type}
    [DecidableEq M] (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (recv : Fin n)
    (sched : List (SyncSigSchedStep n M)) (m : M) : Game :=
  ProbComp.eval do
    let st ← Vector.ofFn <$> OracleComp.pi (P.init κ)
    let st ← runDirectSched P κ sched st
    let (out, _) ← P.onInput κ recv .readInbox st[recv]
    pure (hasInboxMsg m out)

/-- Honest delivery probability of `P` at recipient `recv` along `sched` for message `m`. -/
@[expose] public noncomputable def PlainSyncSigProtocol.acceptProb {n : ℕ} {M S Msg : Type}
    [DecidableEq M] (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (recv : Fin n)
    (sched : List (SyncSigSchedStep n M)) (m : M) : ℝ≥0 :=
  Game.succProbability (P.acceptGame κ recv sched m)

/-- Passively execute `sched` against all honest parties through the dummy adversary. -/
@[expose] public def runHonestSched (n : ℕ) (M Msg : Type) :
    List (SyncSigSchedStep n M) →
      ProbOracleComp (execSpec n (SyncSigIn n M) (SyncSigOut n M)
        (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
        (RoutedNetR (SyncSigOut n M) (Option Msg))) Unit
  | [] => pure ()
  | .partyInput i x :: rest => do
    let _ ← queryParty i x
    runHonestSched n M Msg rest
  | .relay src dst :: rest => do
    let r ← queryAdv (.inr (.step src dst))
    match r with
    | .inr (some m) =>
      let _ ← queryAdv (.inr (.deliver src dst m))
      runHonestSched n M Msg rest
    | _ => runHonestSched n M Msg rest

/-- Execute `sched` by running all peers `i != recv` locally inside `localSt` and interacting
solely with honest party `recv` via `queryParty recv` and the unauthenticated network queries
`step recv dst` / `deliver src recv m`. Never activates any party `i != recv`. -/
@[expose] public def runForgeSched {n : ℕ} {M S Msg : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (recv : Fin n) :
    List (SyncSigSchedStep n M) → Vector (Option S) n →
      ProbOracleComp (execSpec n (SyncSigIn n M) (SyncSigOut n M)
        (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
        (RoutedNetR (SyncSigOut n M) (Option Msg))) (Vector (Option S) n)
  | [], localSt => pure localSt
  | .partyInput i x :: rest, localSt =>
    if i = recv then do
      let _ ← queryParty recv x
      runForgeSched P κ recv rest localSt
    else
      match localSt[i] with
      | some s => do
        let (_, s') ← ProbOracleComp.sample (P.onInput κ i x s)
        runForgeSched P κ recv rest (localSt.set i (some s'))
      | none => runForgeSched P κ recv rest localSt
  | .relay src dst :: rest, localSt =>
    if src = recv then do
      let r ← queryAdv (.inr (.step recv dst))
      match r with
      | .inr (some m) =>
        if dst = recv then do
          let _ ← queryAdv (.inr (.deliver recv recv m))
          runForgeSched P κ recv rest localSt
        else
          match localSt[dst] with
          | some sDst => do
            let sDst' ← ProbOracleComp.sample (P.recv κ dst recv m sDst)
            runForgeSched P κ recv rest (localSt.set dst (some sDst'))
          | none => runForgeSched P κ recv rest localSt
      | _ => runForgeSched P κ recv rest localSt
    else
      match localSt[src] with
      | some sSrc => do
        let (m?, sSrc') ← ProbOracleComp.sample (P.send κ src dst sSrc)
        let localSt1 := localSt.set src (some sSrc')
        match m? with
        | some m =>
          if dst = recv then do
            let _ ← queryAdv (.inr (.deliver src recv m))
            runForgeSched P κ recv rest localSt1
          else
            match localSt1[dst] with
            | some sDst => do
              let sDst' ← ProbOracleComp.sample (P.recv κ dst src m sDst)
              runForgeSched P κ recv rest (localSt1.set dst (some sDst'))
            | none => runForgeSched P κ recv rest localSt1
        | none => runForgeSched P κ recv rest localSt1
      | none => runForgeSched P κ recv rest localSt

/-- Activate a list of peer parties in round `0`, giving `sender` the singleton chain
`{ msg := m0, signers := [sender] }` and every other listed party `empty`. -/
@[expose] public def activatePeersRound0 {n : ℕ} {M Msg : Type}
    (sender : Fin n) (m₀ : M) :
    List (Fin n) →
      ProbOracleComp (execSpec n (SyncSigIn n M) (SyncSigOut n M)
        (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
        (RoutedNetR (SyncSigOut n M) (Option Msg))) Unit
  | [] => pure ()
  | i :: rest => do
    let chains : Finset (SyncSigChain n M) :=
      if i = sender then { { msg := m₀, signers := [sender] } } else ∅
    let _ ← queryParty i (.sendRound 0 chains)
    activatePeersRound0 sender m₀ rest

/-- Passive honest environment: executes `sched kappa` through all honest party ports and passive
relays, then reads `recv`'s inbox and checks `hasInboxMsg (m kappa)`. -/
@[expose] public def honestSyncSigEnv (n : ℕ) (M Msg : Type) [DecidableEq M]
    (recv : Fin n) (sched : ℕ → List (SyncSigSchedStep n M)) (m : ℕ → M) :
    Environment n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg)) :=
  fun κ _ => do
    runHonestSched n M Msg (sched κ)
    let out ← queryParty recv .readInbox
    pure (hasInboxMsg (m κ) out)

/-- Active peer-impersonation environment: never activates any party `i != recv` (in particular
never activates `sender`), simulates all peers `i != recv` locally along `sched kappa` against
honest `recv` over the unauthenticated network, then reads `recv`'s inbox and checks
`hasInboxMsg (m kappa)`. -/
@[expose] public def forgeSyncSigEnv {n : ℕ} {M S Msg : Type} [DecidableEq M]
    (P : PlainSyncSigProtocol n M S Msg) (recv : Fin n)
    (sched : ℕ → List (SyncSigSchedStep n M)) (m : ℕ → M) :
    Environment n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg)) :=
  fun κ _ => do
    let localSt ← ProbOracleComp.sample (initShadow P κ recv)
    let _ ← runForgeSched P κ recv (sched κ) localSt
    let out ← queryParty recv .readInbox
    pure (hasInboxMsg (m κ) out)

/-- Active MITM message-substitution environment: first activates honest `sender` with round-`0`
message `m0 kappa` and every other peer `i notin {sender, recv}` with `empty` (so `fsyncSig` is
unblocked to advance rounds), while feeding honest `recv` a locally simulated execution along
`sched kappa` and testing whether `recv` accepts a substituted message `m1 kappa != m0 kappa`. -/
@[expose] public def mitmSyncSigEnv {n : ℕ} {M S Msg : Type} [DecidableEq M]
    (P : PlainSyncSigProtocol n M S Msg) (sender recv : Fin n)
    (sched : ℕ → List (SyncSigSchedStep n M)) (m₀ m₁ : ℕ → M) :
    Environment n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (RoutedNetR (SyncSigOut n M) (Option Msg)) :=
  fun κ _ => do
    activatePeersRound0 (Msg := Msg) sender (m₀ κ) ((List.finRange n).filter (· ≠ recv))
    let localSt ← ProbOracleComp.sample (initShadow P κ recv)
    let _ ← runForgeSched P κ recv (sched κ) localSt
    let out ← queryParty recv .readInbox
    pure (hasInboxMsg (m₁ κ) out)

/-! ### External and total query budgets -/

private theorem extQB_runHonestSched (n : ℕ) (M Msg : Type) (sched : List (SyncSigSchedStep n M)) :
    ProbOracleComp.IsQueryBounded (runHonestSched n M Msg sched) (2 * sched.length) := by
  induction sched with
  | nil => exact OracleComp.IsCostBounded.pure () 0
  | cons step rest ih =>
    cases step with
    | partyInput i x =>
      dsimp only [runHonestSched, List.length_cons]
      exact (ProbOracleComp.isCostBounded_query_bind (n := 2 * rest.length) fun _ => ih).mono
        (by omega)
    | relay src dst =>
      dsimp only [runHonestSched, List.length_cons]
      refine (ProbOracleComp.isCostBounded_query_bind (n := 2 * rest.length + 1) ?_).mono
        (by omega)
      rintro (_ | (_ | m))
      · exact ih.mono (by omega)
      · exact ih.mono (by omega)
      · exact ProbOracleComp.isCostBounded_query_bind (n := 2 * rest.length) fun _ => ih

private theorem extQB_runForgeSched {n : ℕ} {M S Msg : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (recv : Fin n)
    (sched : List (SyncSigSchedStep n M)) (localSt : Vector (Option S) n) :
    ProbOracleComp.IsQueryBounded (runForgeSched P κ recv sched localSt) (2 * sched.length) := by
  induction sched generalizing localSt with
  | nil => exact OracleComp.IsCostBounded.pure localSt 0
  | cons step rest ih =>
    cases step with
    | partyInput i x =>
      dsimp only [runForgeSched, List.length_cons]
      split_ifs
      · exact (ProbOracleComp.isCostBounded_query_bind (n := 2 * rest.length)
          fun _ => ih localSt).mono (by omega)
      · cases h : localSt[i] with
        | none => exact (ih localSt).mono (by omega)
        | some s =>
          exact (ProbOracleComp.isCostBounded_sample_bind (n := 2 * rest.length)
            fun p : Option (SyncSigOut n M) × S =>
              ih (localSt.set i (some p.2))).mono (by omega)
    | relay src dst =>
      dsimp only [runForgeSched, List.length_cons]
      by_cases hsrc : src = recv
      · simp only [hsrc, ↓reduceIte]
        refine (ProbOracleComp.isCostBounded_query_bind (n := 2 * rest.length + 1) ?_).mono
          (by omega)
        rintro (_ | (_ | m))
        · exact (ih localSt).mono (by omega)
        · exact (ih localSt).mono (by omega)
        · dsimp only
          by_cases hdst : dst = recv
          · simp only [hdst, ↓reduceIte]
            exact ProbOracleComp.isCostBounded_query_bind (n := 2 * rest.length)
              fun _ => ih localSt
          · simp only [hdst, ↓reduceIte]
            cases h : localSt[dst] with
            | none => exact (ih localSt).mono (by omega)
            | some sDst =>
              exact (ProbOracleComp.isCostBounded_sample_bind fun sDst' =>
                ih (localSt.set dst (some sDst'))).mono (by omega)
      · simp only [hsrc, ↓reduceIte]
        cases h : localSt[src] with
        | none => exact (ih localSt).mono (by omega)
        | some sSrc =>
          refine (ProbOracleComp.isCostBounded_sample_bind (n := 2 * rest.length + 1)
            fun ⟨m?, sSrc'⟩ => ?_).mono (by omega)
          cases m? with
          | none => exact (ih (localSt.set src (some sSrc'))).mono (by omega)
          | some m =>
            dsimp only
            by_cases hdst : dst = recv
            · simp only [hdst, ↓reduceIte]
              exact (ProbOracleComp.isCostBounded_query_bind (n := 2 * rest.length)
                fun _ => ih (localSt.set src (some sSrc'))).mono (by omega)
            · simp only [hdst, ↓reduceIte]
              cases h2 : (localSt.set src (some sSrc'))[dst] with
              | none => exact (ih (localSt.set src (some sSrc'))).mono (by omega)
              | some sDst =>
                exact (ProbOracleComp.isCostBounded_sample_bind fun sDst' =>
                  ih ((localSt.set src (some sSrc')).set dst (some sDst'))).mono (by omega)

private abbrev SyncSigExecSpec (n : ℕ) (M Msg : Type) :=
  execSpec n (SyncSigIn n M) (SyncSigOut n M)
    (RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
    (RoutedNetR (SyncSigOut n M) (Option Msg))

private theorem totalQB_queryAdv {n : ℕ} {M Msg : Type}
    (q : RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg)) :
    OracleComp.IsQueryBounded (queryAdv (n := n) (In := SyncSigIn n M)
      (Out := SyncSigOut n M) (AdvR := RoutedNetR (SyncSigOut n M) (Option Msg)) q) 1 :=
  OracleComp.IsCostBounded.query (cost := fun _ => 1) _

private theorem totalQB_queryParty {n : ℕ} {M Msg : Type} (i : Fin n) (x : SyncSigIn n M) :
    OracleComp.IsQueryBounded (queryParty (n := n) (Out := SyncSigOut n M)
      (AdvQ := RoutedNetQ n (SyncSigIn n M) (PlainSyncSigNetQ n Msg))
      (AdvR := RoutedNetR (SyncSigOut n M) (Option Msg)) i x) 1 :=
  OracleComp.IsCostBounded.query (cost := fun _ => 1) _

private theorem totalQB_activatePeersRound0 {n : ℕ} {M Msg : Type}
    (sender : Fin n) (m₀ : M) (ps : List (Fin n)) :
    OracleComp.IsQueryBounded (activatePeersRound0 (Msg := Msg) sender m₀ ps) ps.length := by
  induction ps with
  | nil => exact OracleComp.IsCostBounded.pure () 0
  | cons i rest ih =>
    dsimp only [activatePeersRound0, List.length_cons]
    exact ((totalQB_queryParty i _).bind fun _ => ih).mono (by omega)

private theorem extQB_activatePeersRound0 {n : ℕ} {M Msg : Type}
    (sender : Fin n) (m₀ : M) (ps : List (Fin n)) :
    ProbOracleComp.IsQueryBounded (activatePeersRound0 (Msg := Msg) sender m₀ ps) ps.length :=
  (totalQB_activatePeersRound0 (Msg := Msg) sender m₀ ps).of_le fun q => by
    cases q <;> simp

private theorem length_finRange_filter_ne {n : ℕ} (recv : Fin n) :
    ((List.finRange n).filter (· ≠ recv)).length = n - 1 := by
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hcard : ((List.finRange n).filter (· ≠ recv)).toFinset.card = n - 1 := by
    have heq : ((List.finRange n).filter (· ≠ recv)).toFinset = Finset.univ.erase recv := by
      ext i
      simp [Finset.mem_erase]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ recv), Finset.card_univ, Fintype.card_fin]
  rwa [List.toFinset_card_of_nodup (hnd.filter _)] at hcard

private theorem isQueryBounded_initShadow {n : ℕ} {M S Msg : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (recv : Fin n) {tInit : ℕ}
    (hInit : ∀ i ≠ recv, (P.init κ i).IsQueryBounded tInit) :
    (initShadow P κ recv).IsQueryBounded ((n - 1) * tInit) := by
  dsimp only [initShadow]
  have hpi : (OracleComp.pi fun i =>
      if i = recv then pure none else some <$> P.init κ i).IsQueryBounded
      (∑ i : Fin n, if i = recv then 0 else tInit) := by
    refine OracleComp.isCostBounded_pi_sum
      (c := fun i => if i = recv then 0 else tInit) fun i => ?_
    by_cases hi : i = recv
    · simp only [hi, ↓reduceIte]
      exact OracleComp.IsCostBounded.pure none 0
    · simp only [hi, ↓reduceIte]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hInit i hi)
  have hsum : (∑ i : Fin n, if i = recv then 0 else tInit) = (n - 1) * tInit := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ recv)]
    simp only [↓reduceIte, add_zero]
    rw [Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)]
    simp [Finset.card_erase_of_mem (Finset.mem_univ recv)]
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr hpi).mono (by omega)

private theorem totalQB_runForgeSched_relay {n : ℕ} {M S Msg : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (recv src dst : Fin n) {tStep : ℕ}
    (hSend : ∀ i ≠ recv, ∀ d s, (P.send κ i d s).IsQueryBounded tStep)
    (hRecv : ∀ i ≠ recv, ∀ s₀ m s, (P.recv κ i s₀ m s).IsQueryBounded tStep)
    (rest : List (SyncSigSchedStep n M)) (localSt : Vector (Option S) n)
    (ih : ∀ st, OracleComp.IsQueryBounded (runForgeSched P κ recv rest st)
      (2 * rest.length * (tStep + 1))) :
    OracleComp.IsQueryBounded (runForgeSched P κ recv (.relay src dst :: rest) localSt)
      (2 * (rest.length + 1) * (tStep + 1)) := by
  have hstep : 2 * (rest.length + 1) * (tStep + 1) =
      2 * rest.length * (tStep + 1) + 2 * (tStep + 1) := by
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  dsimp only [runForgeSched]
  by_cases hsrc : src = recv
  · simp only [hsrc, ↓reduceIte]
    refine ((totalQB_queryAdv (.inr (.step recv dst))).bind
      (m := tStep + 1 + 2 * rest.length * (tStep + 1)) fun r => ?_).mono
      (by omega)
    rcases r with _ | (_ | m)
    · exact (ih localSt).mono (by omega)
    · exact (ih localSt).mono (by omega)
    · by_cases hdst : dst = recv
      · simp only [hdst, ↓reduceIte]
        exact ((totalQB_queryAdv (.inr (.deliver recv recv m))).bind fun _ => ih localSt).mono
          (by omega)
      · simp only [hdst, ↓reduceIte]
        cases h : localSt[dst] with
        | none => exact (ih localSt).mono (by omega)
        | some sDst =>
          exact ((Machine.isQueryBounded_sample (hRecv dst hdst recv m sDst)).bind fun sDst' =>
            ih (localSt.set dst (some sDst'))).mono (by omega)
  · simp only [hsrc, ↓reduceIte]
    cases h : localSt[src] with
    | none => exact (ih localSt).mono (by omega)
    | some sSrc =>
      have hs := Machine.isQueryBounded_sample (I := SyncSigExecSpec n M Msg)
        (hSend src hsrc dst sSrc)
      refine (hs.bind (m := tStep + 1 + 2 * rest.length * (tStep + 1)) fun ⟨m?, sSrc'⟩ => ?_).mono
        (by omega)
      cases m? with
      | none => exact (ih (localSt.set src (some sSrc'))).mono (by omega)
      | some m =>
        dsimp only
        by_cases hdst : dst = recv
        · simp only [hdst, ↓reduceIte]
          exact ((totalQB_queryAdv (.inr (.deliver src recv m))).bind fun _ =>
            ih (localSt.set src (some sSrc'))).mono (by omega)
        · simp only [hdst, ↓reduceIte]
          cases h2 : (localSt.set src (some sSrc'))[dst] with
          | none => exact (ih (localSt.set src (some sSrc'))).mono (by omega)
          | some sDst =>
            exact ((Machine.isQueryBounded_sample (hRecv dst hdst src m sDst)).bind fun sDst' =>
              ih ((localSt.set src (some sSrc')).set dst (some sDst'))).mono (by omega)

private theorem totalQB_runForgeSched {n : ℕ} {M S Msg : Type}
    (P : PlainSyncSigProtocol n M S Msg) (κ : ℕ) (recv : Fin n) {tStep : ℕ}
    (hIn : ∀ i ≠ recv, ∀ x s, (P.onInput κ i x s).IsQueryBounded tStep)
    (hSend : ∀ i ≠ recv, ∀ dst s, (P.send κ i dst s).IsQueryBounded tStep)
    (hRecv : ∀ i ≠ recv, ∀ src m s, (P.recv κ i src m s).IsQueryBounded tStep)
    (sched : List (SyncSigSchedStep n M)) (localSt : Vector (Option S) n) :
    OracleComp.IsQueryBounded (runForgeSched P κ recv sched localSt)
      (2 * sched.length * (tStep + 1)) := by
  induction sched generalizing localSt with
  | nil => exact (OracleComp.IsCostBounded.pure localSt 0).mono (Nat.zero_le _)
  | cons step rest ih =>
    cases step with
    | partyInput i x =>
      dsimp only [runForgeSched, List.length_cons]
      have hstep : 2 * (rest.length + 1) * (tStep + 1) =
          2 * rest.length * (tStep + 1) + 2 * (tStep + 1) := by
        simp only [Nat.mul_add, Nat.add_mul]
        omega
      by_cases hi : i = recv
      · simp only [hi, ↓reduceIte]
        exact ((totalQB_queryParty recv x).bind fun _ => ih localSt).mono
          (by omega)
      · simp only [hi, ↓reduceIte]
        cases h : localSt[i] with
        | none => exact (ih localSt).mono (by omega)
        | some s =>
          exact ((Machine.isQueryBounded_sample (hIn i hi x s)).bind fun p =>
            ih (localSt.set i (some p.2))).mono
              (by omega)
    | relay src dst =>
      exact totalQB_runForgeSched_relay P κ recv src dst hSend hRecv rest localSt ih

/-- External query budget `2 * (sched kappa).length + 1` for `honestSyncSigEnv`. -/
public theorem isExtQueryBounded_honestSyncSigEnv (n : ℕ) (M Msg : Type) [DecidableEq M]
    (recv : Fin n) (sched : ℕ → List (SyncSigSchedStep n M)) (m : ℕ → M)
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (honestSyncSigEnv n M Msg recv sched m κ z)
      (2 * (sched κ).length + 1) := by
  dsimp only [honestSyncSigEnv]
  exact ((extQB_runHonestSched n M Msg (sched κ)).bind fun _ =>
    ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- External query budget `2 * (sched kappa).length + 1` for `forgeSyncSigEnv` (independent of `P`'s
internal coin counts). -/
public theorem isExtQueryBounded_forgeSyncSigEnv {n : ℕ} {M S Msg : Type} [DecidableEq M]
    (P : PlainSyncSigProtocol n M S Msg) (recv : Fin n)
    (sched : ℕ → List (SyncSigSchedStep n M)) (m : ℕ → M) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (forgeSyncSigEnv P recv sched m κ z)
      (2 * (sched κ).length + 1) := by
  dsimp only [forgeSyncSigEnv]
  refine ProbOracleComp.isCostBounded_sample_bind fun localSt => ?_
  exact ((extQB_runForgeSched P κ recv (sched κ) localSt).bind fun _ =>
    ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- External query budget `n + 2 * (sched kappa).length` for `mitmSyncSigEnv` (independent of `P`'s
internal coin counts). -/
public theorem isExtQueryBounded_mitmSyncSigEnv {n : ℕ} {M S Msg : Type} [DecidableEq M]
    (P : PlainSyncSigProtocol n M S Msg) (sender recv : Fin n)
    (sched : ℕ → List (SyncSigSchedStep n M)) (m₀ m₁ : ℕ → M) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (mitmSyncSigEnv P sender recv sched m₀ m₁ κ z)
      (n + 2 * (sched κ).length) := by
  dsimp only [mitmSyncSigEnv]
  have hlen := length_finRange_filter_ne recv
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) recv.isLt
  refine ((extQB_activatePeersRound0 (Msg := Msg) sender (m₀ κ)
      ((List.finRange n).filter (· ≠ recv))).bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun localSt =>
      (extQB_runForgeSched P κ recv (sched κ) localSt).bind fun _ =>
        ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Total call budget (private samples plus external queries) for `forgeSyncSigEnv` when all
simulated peers `i != recv` have init/step call budgets `tInit` and `tStep`. -/
public theorem isQueryBounded_forgeSyncSigEnv {n : ℕ} {M S Msg : Type} [DecidableEq M]
    (P : PlainSyncSigProtocol n M S Msg) (recv : Fin n)
    (sched : ℕ → List (SyncSigSchedStep n M)) (m : ℕ → M) (κ : ℕ) (z : List Bool)
    {tInit tStep : ℕ}
    (hInit : ∀ i ≠ recv, (P.init κ i).IsQueryBounded tInit)
    (hIn : ∀ i ≠ recv, ∀ x s, (P.onInput κ i x s).IsQueryBounded tStep)
    (hSend : ∀ i ≠ recv, ∀ dst s, (P.send κ i dst s).IsQueryBounded tStep)
    (hRecv : ∀ i ≠ recv, ∀ src m' s, (P.recv κ i src m' s).IsQueryBounded tStep) :
    OracleComp.IsQueryBounded (forgeSyncSigEnv P recv sched m κ z)
      ((n - 1) * tInit + 2 * (sched κ).length * (tStep + 1) + 1) := by
  dsimp only [forgeSyncSigEnv]
  have hinit := Machine.isQueryBounded_sample (I := SyncSigExecSpec n M Msg)
    (isQueryBounded_initShadow P κ recv hInit)
  refine (hinit.bind fun localSt =>
    (totalQB_runForgeSched P κ recv hIn hSend hRecv (sched κ) localSt).bind fun _ =>
      (totalQB_queryParty recv (.readInbox (n := n) (M := M))).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Total call budget (private samples plus external queries) for `mitmSyncSigEnv` when all
simulated peers `i != recv` have init/step call budgets `tInit` and `tStep`. -/
public theorem isQueryBounded_mitmSyncSigEnv {n : ℕ} {M S Msg : Type} [DecidableEq M]
    (P : PlainSyncSigProtocol n M S Msg) (sender recv : Fin n)
    (sched : ℕ → List (SyncSigSchedStep n M)) (m₀ m₁ : ℕ → M) (κ : ℕ) (z : List Bool)
    {tInit tStep : ℕ}
    (hInit : ∀ i ≠ recv, (P.init κ i).IsQueryBounded tInit)
    (hIn : ∀ i ≠ recv, ∀ x s, (P.onInput κ i x s).IsQueryBounded tStep)
    (hSend : ∀ i ≠ recv, ∀ dst s, (P.send κ i dst s).IsQueryBounded tStep)
    (hRecv : ∀ i ≠ recv, ∀ src m' s, (P.recv κ i src m' s).IsQueryBounded tStep) :
    OracleComp.IsQueryBounded (mitmSyncSigEnv P sender recv sched m₀ m₁ κ z)
      ((n - 1) * tInit + 2 * (sched κ).length * (tStep + 1) + n) := by
  dsimp only [mitmSyncSigEnv]
  have hlen := length_finRange_filter_ne recv
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) recv.isLt
  have hinit := Machine.isQueryBounded_sample (I := SyncSigExecSpec n M Msg)
    (isQueryBounded_initShadow P κ recv hInit)
  refine ((totalQB_activatePeersRound0 (Msg := Msg) sender (m₀ κ)
      ((List.finRange n).filter (· ≠ recv))).bind fun _ =>
    hinit.bind fun localSt =>
      (totalQB_runForgeSched P κ recv hIn hSend hRecv (sched κ) localSt).bind fun _ =>
        (totalQB_queryParty recv (.readInbox (n := n) (M := M))).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)

end Cslib.Crypto.Protocols.UC.SyncSig
