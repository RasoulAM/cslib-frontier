/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Shared Plain-Model Two-Party Unauthenticated-Network Protocol Stack

This module factors out the generic two-party plain-model unauthenticated-network protocol
interface `TwoPartyPlainProtocol`, its UC protocol wrapper `TwoPartyPlainProtocol.toProtocol`
(independent per-party initialization, `O(1)` pair state `S0 x S1`, empty initial network state,
honest party outputs never overwritten), direct/passive/virtual-peer schedule runners
(`runDirectSched`, `runHonestSched`, `runVirtual1Sched`, `runVirtual0Sched`), protocol and
schedule query budgets, and exact `corruptRouter` single-step and schedule `runFrom` laws.

Used by both `CslibFrontier.Crypto.Protocols.UC.Impossibility.AuthenticatedEncryption` and
`CslibFrontier.Crypto.Protocols.UC.Impossibility.RandomOracle`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TwoPartyPlainProtocol`, `TwoPartyPlainNetQ`, `TwoPartyRelayDir`:
  generic plain-model two-party protocol over an unauthenticated point-to-point network.
* `Cslib.Crypto.Protocols.UC.TwoPartyPlainProtocol.toProtocol`: UC wrapper with independent
  per-party initialization and empty initial network state.
* `Cslib.Crypto.Protocols.UC.runDirectSched`, `runHonestSched`, `runVirtual1Sched`,
  `runVirtual0Sched`: direct, passive-relay, and virtual-peer network schedule runners.
* `Cslib.Crypto.Protocols.UC.plainSt`: typed alias for `corruptRouter empty (P.toProtocol kappa
  empty)` states.

## Main results

* `Cslib.Crypto.Protocols.UC.TwoPartyPlainProtocol.toProtocol_isBounded`,
  `TwoPartyPlainProtocol.toProtocol_polyBounded`: per-activation and polynomial protocol budgets.
* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_runHonestSched`,
  `isExtQueryBounded_runVirtual1Sched`, `isExtQueryBounded_runVirtual0Sched`,
  `isQueryBounded_runVirtual0Sched`: external and total query bounds for the schedule runners.
* `Cslib.Crypto.Protocols.UC.runFrom_plain_inl`, `runFrom_plain_inr`,
  `runFrom_runHonestSched`, `runFrom_runVirtual1Sched`, `runFrom_runVirtual0Sched`: exact
  `Machine.closeEval` step and schedule laws at `C = empty`.
-/

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability

/-! ### Generic plain-model two-party unauthenticated-network protocol -/

/-- Generic plain-model two-party protocol over an unauthenticated point-to-point network, with
independent per-party initializers `init0`, `init1` and no shared setup. -/
public structure TwoPartyPlainProtocol (In Out S0 S1 Msg : Type) : Type where
  /-- Independent initialization sampler for party `0`. -/
  init0 : ℕ → ProbComp S0
  /-- Independent initialization sampler for party `1`. -/
  init1 : ℕ → ProbComp S1
  /-- Party-port input transition of party `0`. -/
  onInput0 : ℕ → In → S0 → ProbComp (Option Out × S0)
  /-- Party-port input transition of party `1`. -/
  onInput1 : ℕ → In → S1 → ProbComp (Option Out × S1)
  /-- Outgoing network-message step of party `0`. -/
  send0 : ℕ → S0 → ProbComp (Option Msg × S0)
  /-- Incoming network-message step of party `0`. -/
  recv0 : ℕ → Msg → S0 → ProbComp S0
  /-- Outgoing network-message step of party `1`. -/
  send1 : ℕ → S1 → ProbComp (Option Msg × S1)
  /-- Incoming network-message step of party `1`. -/
  recv1 : ℕ → Msg → S1 → ProbComp S1

/-- Unauthenticated point-to-point network queries for `TwoPartyPlainProtocol`: the adversary may
pull outgoing messages from either party and deliver arbitrary messages to either party. -/
public inductive TwoPartyPlainNetQ (Msg : Type) : Type
  | step0To1
  | deliverTo1 (msg : Msg)
  | step1To0
  | deliverTo0 (msg : Msg)
  deriving DecidableEq, Repr

/-- A single message-relay direction between party `0` and party `1`. -/
public inductive TwoPartyRelayDir : Type
  | toParty1
  | toParty0
  deriving DecidableEq, Repr

/-- UC protocol wrapper for `P : TwoPartyPlainProtocol In Out S0 S1 Msg` over an unauthenticated
network with independent per-party initialization, `O(1)` pair state `S0 x S1`, and empty initial
network state. Party inputs delegate directly to `P.onInput0` / `P.onInput1` without overwriting
honest outputs. -/
@[expose] public def TwoPartyPlainProtocol.toProtocol {In Out S0 S1 Msg : Type}
    (P : TwoPartyPlainProtocol In Out S0 S1 Msg) :
    Protocol 2 In Out (TwoPartyPlainNetQ Msg) (Option Msg) :=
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

/-- Per-activation call budget for `TwoPartyPlainProtocol.toProtocol` from pointwise `ProbComp`
call budgets on the initializer and transition samplers. -/
public theorem TwoPartyPlainProtocol.toProtocol_isBounded {In Out S0 S1 Msg : Type}
    (P : TwoPartyPlainProtocol In Out S0 S1 Msg) (κ : ℕ) (C : Finset (Fin 2)) {t0 t1 tStep : ℕ}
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
      · simp only [TwoPartyPlainProtocol.toProtocol, hi, ↓reduceIte]
        exact (Machine.isQueryBounded_sample (hIn0 x st.1).bind_pure).mono (le_max_right _ _)
      · simp only [TwoPartyPlainProtocol.toProtocol, hi, ↓reduceIte]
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

/-- Polynomial call budget for `TwoPartyPlainProtocol.toProtocol` from polynomial `ProbComp` call
budgets on the initializer and transition samplers. -/
public theorem TwoPartyPlainProtocol.toProtocol_polyBounded {In Out S0 S1 Msg : Type}
    (P : TwoPartyPlainProtocol In Out S0 S1 Msg) (p0 p1 pStep : Polynomial ℕ)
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

/-! ### Schedule runners -/

/-- Execute `sched` directly on local party states `(s0, s1)`. -/
@[expose] public def runDirectSched {In Out S0 S1 Msg : Type}
    (P : TwoPartyPlainProtocol In Out S0 S1 Msg) (κ : ℕ) :
    List TwoPartyRelayDir → S0 → S1 → ProbComp (S0 × S1)
  | [], s0, s1 => pure (s0, s1)
  | .toParty1 :: rest, s0, s1 => do
    let (m?, s0') ← P.send0 κ s0
    match m? with
    | some m =>
      let s1' ← P.recv1 κ m s1
      runDirectSched P κ rest s0' s1'
    | none => runDirectSched P κ rest s0' s1
  | .toParty0 :: rest, s0, s1 => do
    let (m?, s1') ← P.send1 κ s1
    match m? with
    | some m =>
      let s0' ← P.recv0 κ m s0
      runDirectSched P κ rest s0' s1'
    | none => runDirectSched P κ rest s0 s1'

/-- Passively relay `sched` between honest parties `0` and `1` through the dummy adversary. -/
@[expose] public def runHonestSched (In Out Msg : Type) :
    List TwoPartyRelayDir →
      ProbOracleComp (execSpec 2 In Out (RoutedNetQ 2 In (TwoPartyPlainNetQ Msg))
        (RoutedNetR Out (Option Msg))) Unit
  | [] => pure ()
  | .toParty1 :: rest => do
    let r ← queryAdv (.inr .step0To1)
    match r with
    | .inr (some m) =>
      let _ ← queryAdv (.inr (.deliverTo1 m))
      runHonestSched In Out Msg rest
    | _ => runHonestSched In Out Msg rest
  | .toParty0 :: rest => do
    let r ← queryAdv (.inr .step1To0)
    match r with
    | .inr (some m) =>
      let _ ← queryAdv (.inr (.deliverTo0 m))
      runHonestSched In Out Msg rest
    | _ => runHonestSched In Out Msg rest

/-- Replay `sched` between real party `0` and a locally simulated virtual party `1` state `s1` via
the unauthenticated network queries `step0To1` and `deliverTo0` (never contacting party `1`). -/
@[expose] public def runVirtual1Sched {In Out S0 S1 Msg : Type}
    (P : TwoPartyPlainProtocol In Out S0 S1 Msg) (κ : ℕ) :
    List TwoPartyRelayDir → S1 →
      ProbOracleComp (execSpec 2 In Out (RoutedNetQ 2 In (TwoPartyPlainNetQ Msg))
        (RoutedNetR Out (Option Msg))) S1
  | [], s1 => pure s1
  | .toParty1 :: rest, s1 => do
    let r ← queryAdv (.inr .step0To1)
    match r with
    | .inr (some m) =>
      let s1' ← ProbOracleComp.sample (P.recv1 κ m s1)
      runVirtual1Sched P κ rest s1'
    | _ => runVirtual1Sched P κ rest s1
  | .toParty0 :: rest, s1 => do
    let (m?, s1') ← ProbOracleComp.sample (P.send1 κ s1)
    match m? with
    | some m =>
      let _ ← queryAdv (.inr (.deliverTo0 m))
      runVirtual1Sched P κ rest s1'
    | none => runVirtual1Sched P κ rest s1'

/-- Replay `sched` between a locally simulated virtual party `0` state `s0` and real party `1` via
the unauthenticated network queries `step1To0` and `deliverTo1` (never contacting party `0`). -/
@[expose] public def runVirtual0Sched {In Out S0 S1 Msg : Type}
    (P : TwoPartyPlainProtocol In Out S0 S1 Msg) (κ : ℕ) :
    List TwoPartyRelayDir → S0 →
      ProbOracleComp (execSpec 2 In Out (RoutedNetQ 2 In (TwoPartyPlainNetQ Msg))
        (RoutedNetR Out (Option Msg))) S0
  | [], s0 => pure s0
  | .toParty1 :: rest, s0 => do
    let (m?, s0') ← ProbOracleComp.sample (P.send0 κ s0)
    match m? with
    | some m =>
      let _ ← queryAdv (.inr (.deliverTo1 m))
      runVirtual0Sched P κ rest s0'
    | none => runVirtual0Sched P κ rest s0'
  | .toParty0 :: rest, s0 => do
    let r ← queryAdv (.inr .step1To0)
    match r with
    | .inr (some m) =>
      let s0' ← ProbOracleComp.sample (P.recv0 κ m s0)
      runVirtual0Sched P κ rest s0'
    | _ => runVirtual0Sched P κ rest s0

/-! ### Schedule query budgets -/

/-- External query budget `2 * sched.length` for `runHonestSched`. -/
public theorem isExtQueryBounded_runHonestSched (In Out Msg : Type)
    (sched : List TwoPartyRelayDir) :
    ProbOracleComp.IsQueryBounded (runHonestSched In Out Msg sched) (2 * sched.length) := by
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

/-- External query budget `sched.length` for `runVirtual1Sched`. -/
public theorem isExtQueryBounded_runVirtual1Sched {In Out S0 S1 Msg : Type}
    (P : TwoPartyPlainProtocol In Out S0 S1 Msg) (κ : ℕ) (sched : List TwoPartyRelayDir)
    (s1 : S1) :
    ProbOracleComp.IsQueryBounded (runVirtual1Sched P κ sched s1) sched.length := by
  induction sched generalizing s1 with
  | nil => exact OracleComp.IsCostBounded.pure s1 0
  | cons dir rest ih =>
    cases dir with
    | toParty1 =>
      dsimp only [runVirtual1Sched, List.length_cons]
      refine ProbOracleComp.isCostBounded_query_bind (n := rest.length) fun r => ?_
      rcases r with _ | (_ | m)
      · exact ih s1
      · exact ih s1
      · exact ProbOracleComp.isCostBounded_sample_bind fun s1' => ih s1'
    | toParty0 =>
      dsimp only [runVirtual1Sched, List.length_cons]
      refine ProbOracleComp.isCostBounded_sample_bind fun ⟨m?, s1'⟩ => ?_
      cases m? with
      | none => exact (ih s1').mono (by omega)
      | some _ =>
        exact ProbOracleComp.isCostBounded_query_bind (n := rest.length) fun _ => ih s1'

/-- External query budget `sched.length` for `runVirtual0Sched`. -/
public theorem isExtQueryBounded_runVirtual0Sched {In Out S0 S1 Msg : Type}
    (P : TwoPartyPlainProtocol In Out S0 S1 Msg) (κ : ℕ) (sched : List TwoPartyRelayDir)
    (s0 : S0) :
    ProbOracleComp.IsQueryBounded (runVirtual0Sched P κ sched s0) sched.length := by
  induction sched generalizing s0 with
  | nil => exact OracleComp.IsCostBounded.pure s0 0
  | cons dir rest ih =>
    cases dir with
    | toParty1 =>
      dsimp only [runVirtual0Sched, List.length_cons]
      refine ProbOracleComp.isCostBounded_sample_bind fun ⟨m?, s0'⟩ => ?_
      cases m? with
      | none => exact (ih s0').mono (by omega)
      | some _ =>
        exact ProbOracleComp.isCostBounded_query_bind (n := rest.length) fun _ => ih s0'
    | toParty0 =>
      dsimp only [runVirtual0Sched, List.length_cons]
      refine ProbOracleComp.isCostBounded_query_bind (n := rest.length) fun r => ?_
      rcases r with _ | (_ | m)
      · exact ih s0
      · exact ih s0
      · exact ProbOracleComp.isCostBounded_sample_bind fun s0' => ih s0'

/-- Total call budget `sched.length * (tStep + 1)` for `runVirtual0Sched`. -/
public theorem isQueryBounded_runVirtual0Sched {In Out S0 S1 Msg : Type}
    (P : TwoPartyPlainProtocol In Out S0 S1 Msg) (κ : ℕ) {tStep : ℕ}
    (hS0 : ∀ s, (P.send0 κ s).IsQueryBounded tStep)
    (hR0 : ∀ m s, (P.recv0 κ m s).IsQueryBounded tStep)
    (sched : List TwoPartyRelayDir) (s0 : S0) :
    OracleComp.IsQueryBounded (runVirtual0Sched P κ sched s0) (sched.length * (tStep + 1)) := by
  induction sched generalizing s0 with
  | nil => exact (OracleComp.IsCostBounded.pure s0 0).mono (by simp)
  | cons dir rest ih =>
    cases dir with
    | toParty1 =>
      dsimp only [runVirtual0Sched, List.length_cons]
      have hs := Machine.isQueryBounded_sample (I := execSpec 2 In Out
        (RoutedNetQ 2 In (TwoPartyPlainNetQ Msg)) (RoutedNetR Out (Option Msg))) (hS0 s0)
      have hcont : ∀ p : Option Msg × S0,
          OracleComp.IsQueryBounded
            (match p.1 with
              | some m => do
                let _ ← queryAdv (n := 2) (In := In) (Out := Out)
                  (AdvQ := RoutedNetQ 2 In (TwoPartyPlainNetQ Msg))
                  (AdvR := RoutedNetR Out (Option Msg))
                  (Sum.inr (TwoPartyPlainNetQ.deliverTo1 m))
                runVirtual0Sched P κ rest p.2
              | none => runVirtual0Sched P κ rest p.2)
            (1 + rest.length * (tStep + 1)) := by
        rintro ⟨_ | m, s0'⟩
        · exact (ih s0').mono (by omega)
        · have hq : OracleComp.IsQueryBounded (queryAdv (n := 2) (In := In) (Out := Out)
              (AdvQ := RoutedNetQ 2 In (TwoPartyPlainNetQ Msg))
              (AdvR := RoutedNetR Out (Option Msg))
              (Sum.inr (TwoPartyPlainNetQ.deliverTo1 m))) 1 :=
            OracleComp.IsCostBounded.query (cost := fun _ => 1) _
          exact (hq.bind fun _ => ih s0').mono (by omega)
      exact (hs.bind hcont).mono (by
        rw [Nat.add_mul, Nat.one_mul]
        omega)
    | toParty0 =>
      dsimp only [runVirtual0Sched, List.length_cons]
      have hq : OracleComp.IsQueryBounded (queryAdv (n := 2) (In := In) (Out := Out)
          (AdvQ := RoutedNetQ 2 In (TwoPartyPlainNetQ Msg))
          (AdvR := RoutedNetR Out (Option Msg))
          (Sum.inr TwoPartyPlainNetQ.step1To0)) 1 :=
        OracleComp.IsCostBounded.query (cost := fun _ => 1) _
      have hcont : ∀ r : RoutedNetR Out (Option Msg),
          OracleComp.IsQueryBounded
            (match r with
              | .inr (some m) => do
                let s0' ← ProbOracleComp.sample (P.recv0 κ m s0)
                runVirtual0Sched P κ rest s0'
              | _ => runVirtual0Sched P κ rest s0)
            (tStep + rest.length * (tStep + 1)) := by
        rintro (_ | (_ | m))
        · exact (ih s0).mono (by omega)
        · exact (ih s0).mono (by omega)
        · exact ((Machine.isQueryBounded_sample (hR0 m s0)).bind fun s0' => ih s0').mono (by omega)
      exact (hq.bind hcont).mono (by
        rw [Nat.add_mul, Nat.one_mul]
        omega)

/-! ### Exact `corruptRouter` step and schedule execution laws at `C = empty` -/

/-- Typed alias for the state `(s0, s1)` of `corruptRouter empty (P.toProtocol kappa empty)`. -/
@[expose] public def plainSt {In Out S0 S1 Msg : Type}
    (P : TwoPartyPlainProtocol In Out S0 S1 Msg) (κ : ℕ) (s0 : S0) (s1 : S1) :
    (corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).State :=
  (s0, s1)

/-- Exact single-step `Machine.closeEval` law for a party-port query at `C = empty`. -/
public theorem runFrom_plain_inl {In Out S0 S1 Msg α : Type}
    (P : TwoPartyPlainProtocol In Out S0 S1 Msg) (κ : ℕ) (i : Fin 2) (x : In)
    (k : Option Out → ProbOracleComp
      (execSpec 2 In Out (RoutedNetQ 2 In (TwoPartyPlainNetQ Msg))
        (RoutedNetR Out (Option Msg))) α)
    (s0 : S0) (s1 : S1) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (queryParty i x >>= k) (plainSt P κ s0 s1)) =
      if i = 0 then
        (P.onInput0 κ x s0).eval.bind fun p =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k p.1) (plainSt P κ p.2 s1))
      else
        (P.onInput1 κ x s1).eval.bind fun p =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k p.1) (plainSt P κ s0 p.2)) := by
  rw [queryParty, Machine.closeEval_runFrom_query_bind,
    corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty i)]
  have hstep : Machine.closeEval
      (((P.toProtocol κ ∅).handle (Sum.inl (i, x))).run (plainSt P κ s0 s1)) =
    if i = 0 then (P.onInput0 κ x s0).eval.bind fun p => PMF.pure (p.1, plainSt P κ p.2 s1)
    else (P.onInput1 κ x s1).eval.bind fun p => PMF.pure (p.1, plainSt P κ s0 p.2) := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, TwoPartyPlainProtocol.toProtocol, plainSt, StateT.run,
        Machine.closeEval_sample, ProbComp.eval_bind, ProbComp.eval_pure]
      rfl
    · simp only [hi, ↓reduceIte, TwoPartyPlainProtocol.toProtocol, plainSt, StateT.run,
        Machine.closeEval_sample, ProbComp.eval_bind, ProbComp.eval_pure]
      rfl
  refine (congrArg (fun μ => PMF.bind μ _) hstep).trans ?_
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    exact (PMF.bind_bind (P.onInput0 κ x s0).eval _ _).trans
      (congrArg (PMF.bind _) (funext fun p => PMF.pure_bind (p.1, plainSt P κ p.2 s1) _))
  · simp only [hi, ↓reduceIte]
    exact (PMF.bind_bind (P.onInput1 κ x s1).eval _ _).trans
      (congrArg (PMF.bind _) (funext fun p => PMF.pure_bind (p.1, plainSt P κ s0 p.2) _))

/-- Exact single-step `Machine.closeEval` law for a network query at `C = empty`. -/
public theorem runFrom_plain_inr {In Out S0 S1 Msg α : Type}
    (P : TwoPartyPlainProtocol In Out S0 S1 Msg) (κ : ℕ) (nq : TwoPartyPlainNetQ Msg)
    (k : RoutedNetR Out (Option Msg) → ProbOracleComp
      (execSpec 2 In Out (RoutedNetQ 2 In (TwoPartyPlainNetQ Msg))
        (RoutedNetR Out (Option Msg))) α)
    (s0 : S0) (s1 : S1) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (queryAdv (.inr nq) >>= k) (plainSt P κ s0 s1)) =
      match nq with
      | .step0To1 =>
        (P.send0 κ s0).eval.bind fun p =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k (.inr p.1)) (plainSt P κ p.2 s1))
      | .deliverTo1 m =>
        (P.recv1 κ m s1).eval.bind fun s1' =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k (.inr none)) (plainSt P κ s0 s1'))
      | .step1To0 =>
        (P.send1 κ s1).eval.bind fun p =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k (.inr p.1)) (plainSt P κ s0 p.2))
      | .deliverTo0 m =>
        (P.recv0 κ m s0).eval.bind fun s0' =>
          Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
            (k (.inr none)) (plainSt P κ s0' s1)) := by
  rw [queryAdv, Machine.closeEval_runFrom_query_bind]
  have hstep : Machine.closeEval
      (((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).handle
        (Sum.inr (Sum.inr nq))).run (plainSt P κ s0 s1)) =
    match nq with
    | .step0To1 =>
      (P.send0 κ s0).eval.bind fun p => PMF.pure (Sum.inr p.1, plainSt P κ p.2 s1)
    | .deliverTo1 m =>
      (P.recv1 κ m s1).eval.bind fun s1' => PMF.pure (Sum.inr none, plainSt P κ s0 s1')
    | .step1To0 =>
      (P.send1 κ s1).eval.bind fun p => PMF.pure (Sum.inr p.1, plainSt P κ s0 p.2)
    | .deliverTo0 m =>
      (P.recv0 κ m s0).eval.bind fun s0' => PMF.pure (Sum.inr none, plainSt P κ s0' s1) := by
    refine (closeEval_corruptRouter_inr_inr (∅ : Finset (Fin 2)) (P.toProtocol κ ∅) nq
      (s0, s1)).trans ?_
    cases nq <;>
      simp only [TwoPartyPlainProtocol.toProtocol, StateT.run, Machine.closeEval_sample,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    all_goals rfl
  refine (congrArg (fun μ => PMF.bind μ _) hstep).trans ?_
  cases nq <;> simp only [PMF.bind_bind, PMF.pure_bind]

/-- Exact `Machine.closeEval` law for passively relaying `sched` via `runHonestSched`. -/
public theorem runFrom_runHonestSched {In Out S0 S1 Msg α : Type}
    (P : TwoPartyPlainProtocol In Out S0 S1 Msg) (κ : ℕ) (sched : List TwoPartyRelayDir)
    (k : Unit → ProbOracleComp
      (execSpec 2 In Out (RoutedNetQ 2 In (TwoPartyPlainNetQ Msg))
        (RoutedNetR Out (Option Msg))) α)
    (s0 : S0) (s1 : S1) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (runHonestSched In Out Msg sched >>= k) (plainSt P κ s0 s1)) =
      (runDirectSched P κ sched s0 s1).eval.bind fun p =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (k ()) (plainSt P κ p.1 p.2)) := by
  induction sched generalizing s0 s1 with
  | nil =>
    simp only [runHonestSched, runDirectSched, pure_bind, ProbComp.eval_pure, PMF.pure_bind]
  | cons dir rest ih =>
    cases dir with
    | toParty1 =>
      simp only [runHonestSched, runDirectSched, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      rw [runFrom_plain_inr]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s0'⟩ => ?_)
      cases m? with
      | none => exact ih s0' s1
      | some m =>
        dsimp only
        rw [bind_assoc, runFrom_plain_inr]
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun s1' => ih s0' s1')
    | toParty0 =>
      simp only [runHonestSched, runDirectSched, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      rw [runFrom_plain_inr]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s1'⟩ => ?_)
      cases m? with
      | none => exact ih s0 s1'
      | some m =>
        dsimp only
        rw [bind_assoc, runFrom_plain_inr]
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun s0' => ih s0' s1')

/-- Exact `Machine.closeEval` law for running `sched` against real party `0` and virtual party `1`
via `runVirtual1Sched`. -/
public theorem runFrom_runVirtual1Sched {In Out S0 S1 Msg α : Type}
    (P : TwoPartyPlainProtocol In Out S0 S1 Msg) (κ : ℕ) (sched : List TwoPartyRelayDir)
    (k : S1 → ProbOracleComp
      (execSpec 2 In Out (RoutedNetQ 2 In (TwoPartyPlainNetQ Msg))
        (RoutedNetR Out (Option Msg))) α)
    (s0 : S0) (s1Real s1Virt : S1) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (runVirtual1Sched P κ sched s1Virt >>= k) (plainSt P κ s0 s1Real)) =
      (runDirectSched P κ sched s0 s1Virt).eval.bind fun p =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (k p.2) (plainSt P κ p.1 s1Real)) := by
  induction sched generalizing s0 s1Virt with
  | nil =>
    simp only [runVirtual1Sched, runDirectSched, pure_bind, ProbComp.eval_pure, PMF.pure_bind]
  | cons dir rest ih =>
    cases dir with
    | toParty1 =>
      simp only [runVirtual1Sched, runDirectSched, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      rw [runFrom_plain_inr]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s0'⟩ => ?_)
      cases m? with
      | none => exact ih s0' s1Virt
      | some m =>
        dsimp only
        rw [bind_assoc, Machine.closeEval_runFrom_sample_bind]
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun s1' => ih s0' s1')
    | toParty0 =>
      simp only [runVirtual1Sched, runDirectSched, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      rw [Machine.closeEval_runFrom_sample_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s1'⟩ => ?_)
      cases m? with
      | none => exact ih s0 s1'
      | some m =>
        dsimp only
        rw [bind_assoc, runFrom_plain_inr]
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun s0' => ih s0' s1')

/-- Exact `Machine.closeEval` law for running `sched` against virtual party `0` and real party `1`
via `runVirtual0Sched`. -/
public theorem runFrom_runVirtual0Sched {In Out S0 S1 Msg α : Type}
    (P : TwoPartyPlainProtocol In Out S0 S1 Msg) (κ : ℕ) (sched : List TwoPartyRelayDir)
    (k : S0 → ProbOracleComp
      (execSpec 2 In Out (RoutedNetQ 2 In (TwoPartyPlainNetQ Msg))
        (RoutedNetR Out (Option Msg))) α)
    (s0Real s0Virt : S0) (s1 : S1) :
    Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (runVirtual0Sched P κ sched s0Virt >>= k) (plainSt P κ s0Real s1)) =
      (runDirectSched P κ sched s0Virt s1).eval.bind fun p =>
        Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
          (k p.1) (plainSt P κ s0Real p.2)) := by
  induction sched generalizing s0Virt s1 with
  | nil =>
    simp only [runVirtual0Sched, runDirectSched, pure_bind, ProbComp.eval_pure, PMF.pure_bind]
  | cons dir rest ih =>
    cases dir with
    | toParty1 =>
      simp only [runVirtual0Sched, runDirectSched, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      rw [Machine.closeEval_runFrom_sample_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s0'⟩ => ?_)
      cases m? with
      | none => exact ih s0' s1
      | some m =>
        dsimp only
        rw [bind_assoc, runFrom_plain_inr]
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun s1' => ih s0' s1')
    | toParty0 =>
      simp only [runVirtual0Sched, runDirectSched, bind_assoc, ProbComp.eval_bind, PMF.bind_bind]
      rw [runFrom_plain_inr]
      refine congrArg (PMF.bind _) (funext fun ⟨m?, s1'⟩ => ?_)
      cases m? with
      | none => exact ih s0Virt s1'
      | some m =>
        dsimp only
        rw [bind_assoc, Machine.closeEval_runFrom_sample_bind]
        simp only [ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun s0' => ih s0' s1')

end Cslib.Crypto.Protocols.UC
