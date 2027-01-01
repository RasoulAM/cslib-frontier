/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.TwoPartyPlain
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Definitions for Plain-Model Unauthenticated-Network Random-Oracle Impossibility

This module defines the RO-specific marginal output samplers (`party0Out`, `party1Out`),
split-view consistency games (`splitAgreeGame`, `splitAgreeProb`, `splitDisagreeGame`,
`splitDisagreeProb`), distinguishing environments (`splitViewROEnv`, `predictROEnv`,
`directSplitROEnv`, `guessROEnv`), and their external/total query budgets on top of the shared
`TwoPartyPlainProtocol` stack (`CslibFrontier.Crypto.Protocols.UC.Impossibility.TwoPartyPlain`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.RO.party0Out`, `party1Out`, `splitAgreeGame`, `splitAgreeProb`,
  `splitDisagreeGame`, `splitDisagreeProb`: marginal output samplers and split-view consistency
  games and probabilities.
* `Cslib.Crypto.Protocols.UC.RO.splitViewROEnv`, `predictROEnv`: constructive network-partition
  split-view and local-simulation unpredictability environments at `C = empty`.
* `Cslib.Crypto.Protocols.UC.RO.directSplitROEnv`, `guessROEnv`: zero-coin 2-query and 1-query
  environments at `C = empty` used to eliminate `P`-call-budget hypotheses on the headline UC
  impossibility theorems.

## Main results

* `Cslib.Crypto.Protocols.UC.RO.isExtQueryBounded_splitViewROEnv`,
  `isExtQueryBounded_predictROEnv`: external query budgets (independent of `P`'s internal coins).
* `Cslib.Crypto.Protocols.UC.RO.isExtQueryBounded_directSplitROEnv`,
  `isQueryBounded_directSplitROEnv`, `isExtQueryBounded_guessROEnv`,
  `isQueryBounded_guessROEnv`: exact constant query budgets `2` and `1` (0 private coins).
-/

namespace Cslib.Crypto.Protocols.UC.RO

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Marginal output samplers and consistency games -/

/-- Marginal output distribution of honest party `0` queried on `q` after running `preSched`. -/
@[expose] public def party0Out {Query Value S0 S1 Msg : Type}
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg) (κ : ℕ) (preSched : List TwoPartyRelayDir)
    (q : Query) : ProbComp (Option Value) := do
  let s0 ← P.init0 κ
  let s1 ← P.init1 κ
  let (s0, _) ← runDirectSched P κ preSched s0 s1
  let (v0?, _) ← P.onInput0 κ q s0
  pure v0?

/-- Marginal output distribution of honest party `1` queried on `q` after running `preSched`,
querying party `0` on `q`, and running `midSched`. -/
@[expose] public def party1Out {Query Value S0 S1 Msg : Type}
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg) (κ : ℕ)
    (preSched midSched : List TwoPartyRelayDir) (q : Query) : ProbComp (Option Value) := do
  let s0 ← P.init0 κ
  let s1 ← P.init1 κ
  let (s0, s1) ← runDirectSched P κ preSched s0 s1
  let (_, s0) ← P.onInput0 κ q s0
  let (_, s1) ← runDirectSched P κ midSched s0 s1
  let (v1?, _) ← P.onInput1 κ q s1
  pure v1?

/-- Independent split-view agreement game: draw `v0?` from `party0Out P` and `v1?` independently
from `party1Out P`, and accept iff both return the same `some v`. -/
@[expose] public noncomputable def splitAgreeGame {Query Value S0 S1 Msg : Type}
    [DecidableEq Value] (P : TwoPartyPlainProtocol Query Value S0 S1 Msg) (κ : ℕ)
    (preSched midSched : List TwoPartyRelayDir) (q : Query) : Game :=
  ProbComp.eval do
    let v0? ← party0Out P κ preSched q
    let v1? ← party1Out P κ preSched midSched q
    pure (decide (v0?.isSome ∧ v0? = v1?))

/-- Independent split-view agreement probability of `P` along `(preSched, midSched)`. -/
@[expose] public noncomputable def splitAgreeProb {Query Value S0 S1 Msg : Type}
    [DecidableEq Value] (P : TwoPartyPlainProtocol Query Value S0 S1 Msg) (κ : ℕ)
    (preSched midSched : List TwoPartyRelayDir) (q : Query) : ℝ≥0 :=
  Game.succProbability (splitAgreeGame P κ preSched midSched q)

/-- Independent split-view disagreement game: draw `v0?` from `party0Out P` and `v1?` independently
from `party1Out P`, and accept iff `v0? = none` or `v0? != v1?` (exact complement of
`splitAgreeGame`). -/
@[expose] public noncomputable def splitDisagreeGame {Query Value S0 S1 Msg : Type}
    [DecidableEq Value] (P : TwoPartyPlainProtocol Query Value S0 S1 Msg) (κ : ℕ)
    (preSched midSched : List TwoPartyRelayDir) (q : Query) : Game :=
  ProbComp.eval do
    let v0? ← party0Out P κ preSched q
    let v1? ← party1Out P κ preSched midSched q
    pure (decide (v0?.isNone ∨ v0? ≠ v1?))

/-- Independent split-view disagreement probability of `P` along `(preSched, midSched)`. -/
@[expose] public noncomputable def splitDisagreeProb {Query Value S0 S1 Msg : Type}
    [DecidableEq Value] (P : TwoPartyPlainProtocol Query Value S0 S1 Msg) (κ : ℕ)
    (preSched midSched : List TwoPartyRelayDir) (q : Query) : ℝ≥0 :=
  Game.succProbability (splitDisagreeGame P κ preSched midSched q)

/-! ### Distinguishing environments -/

/-- Active network-partition (split-view) environment at `C = empty`: interacts with real party `0`
through a virtual peer `1` along `preSched`, queries party `0` on `q kappa`, then independently
interacts with real party `1` through a virtual peer `0` along `preSched`, local `onInput0`, and
`midSched`, queries party `1` on `q kappa`, and outputs `true` iff `v0? = none` or `v0? != v1?`. -/
@[expose] public def splitViewROEnv {Query Value S0 S1 Msg : Type} [DecidableEq Value]
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg)
    (preSched midSched : ℕ → List TwoPartyRelayDir) (q : ℕ → Query) :
    Environment 2 Query Value
      (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR Value (Option Msg)) :=
  fun κ _ => do
    let s1Virt ← ProbOracleComp.sample (P.init1 κ)
    let _ ← runVirtual1Sched P κ (preSched κ) s1Virt
    let v0? ← queryParty 0 (q κ)
    let s0Virt ← ProbOracleComp.sample (P.init0 κ)
    let s0Virt ← runVirtual0Sched P κ (preSched κ) s0Virt
    let (_, s0Virt) ← ProbOracleComp.sample (P.onInput0 κ (q κ) s0Virt)
    let _ ← runVirtual0Sched P κ (midSched κ) s0Virt
    let v1? ← queryParty 1 (q κ)
    pure (decide (v0?.isNone ∨ v0? ≠ v1?))

/-- Local-simulation unpredictability environment at `C = empty`: locally simulates party `1`'s
honest output `v1Sim?` (without any oracle calls), interacts with real party `0` via virtual
peer `1` along `preSched`, queries party `0` at `q kappa`, and outputs `true` iff both return the
same `some v`. -/
@[expose] public def predictROEnv {Query Value S0 S1 Msg : Type} [DecidableEq Value]
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg)
    (preSched midSched : ℕ → List TwoPartyRelayDir) (q : ℕ → Query) :
    Environment 2 Query Value
      (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR Value (Option Msg)) :=
  fun κ _ => do
    let v1Sim? ← ProbOracleComp.sample (party1Out P κ (preSched κ) (midSched κ) (q κ))
    let s1Virt ← ProbOracleComp.sample (P.init1 κ)
    let _ ← runVirtual1Sched P κ (preSched κ) s1Virt
    let v0? ← queryParty 0 (q κ)
    pure (decide (v1Sim?.isSome ∧ v0? = v1Sim?))

/-- Zero-coin 2-query split-view environment at `C = empty`: queries party `0` on `q kappa`, then
queries party `1` on `q kappa` with no network relays, and outputs `true` iff `v0? = none` or
`v0? != v1?`. -/
@[expose] public def directSplitROEnv {Query Value Msg : Type} [DecidableEq Value]
    (q : ℕ → Query) :
    Environment 2 Query Value
      (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR Value (Option Msg)) :=
  fun κ _ => do
    let v0? ← queryParty 0 (q κ)
    let v1? ← queryParty 1 (q κ)
    pure (decide (v0?.isNone ∨ v0? ≠ v1?))

/-- Zero-coin 1-query fixed-guess environment at `C = empty`: queries party `0` on `q kappa` and
outputs `true` iff `guess kappa` is `some v` and matches party `0`'s output. -/
@[expose] public def guessROEnv {Query Value Msg : Type} [DecidableEq Value]
    (q : ℕ → Query) (guess : ℕ → Option Value) :
    Environment 2 Query Value
      (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR Value (Option Msg)) :=
  fun κ _ => do
    let v0? ← queryParty 0 (q κ)
    pure (decide ((guess κ).isSome ∧ v0? = guess κ))

/-! ### External and total query budgets -/

/-- External query budget `2 * (preSched kappa).length + (midSched kappa).length + 2` for
`splitViewROEnv` (independent of `P`'s internal coin counts). -/
public theorem isExtQueryBounded_splitViewROEnv {Query Value S0 S1 Msg : Type} [DecidableEq Value]
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg)
    (preSched midSched : ℕ → List TwoPartyRelayDir) (q : ℕ → Query) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (splitViewROEnv P preSched midSched q κ z)
      (2 * (preSched κ).length + (midSched κ).length + 2) := by
  dsimp only [splitViewROEnv]
  refine ProbOracleComp.isCostBounded_sample_bind fun s1 => ?_
  refine ((isExtQueryBounded_runVirtual1Sched P κ (preSched κ) s1).bind fun _ =>
    ProbOracleComp.isCostBounded_query_bind (n := (preSched κ).length + (midSched κ).length + 1)
      fun _ => ProbOracleComp.isCostBounded_sample_bind fun s0 =>
        ((isExtQueryBounded_runVirtual0Sched P κ (preSched κ) s0).bind fun s0' =>
          ProbOracleComp.isCostBounded_sample_bind (s := P.onInput0 κ (q κ) s0')
            (n := (midSched κ).length + 1) fun p =>
              ((isExtQueryBounded_runVirtual0Sched P κ (midSched κ) p.2).bind fun _ =>
                ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
                  OracleComp.IsCostBounded.pure _ 0).mono (by omega)).mono (by omega)).mono
    (by omega)

/-- External query budget `(preSched kappa).length + 1` for `predictROEnv` (independent of `P`'s
internal coin counts). -/
public theorem isExtQueryBounded_predictROEnv {Query Value S0 S1 Msg : Type} [DecidableEq Value]
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg)
    (preSched midSched : ℕ → List TwoPartyRelayDir) (q : ℕ → Query) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (predictROEnv P preSched midSched q κ z)
      ((preSched κ).length + 1) := by
  dsimp only [predictROEnv]
  refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  refine ProbOracleComp.isCostBounded_sample_bind fun s1 => ?_
  refine ((isExtQueryBounded_runVirtual1Sched P κ (preSched κ) s1).bind fun _ =>
    ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- External query budget `2` for `directSplitROEnv`. -/
public theorem isExtQueryBounded_directSplitROEnv {Query Value Msg : Type} [DecidableEq Value]
    (q : ℕ → Query) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (directSplitROEnv (Value := Value) (Msg := Msg) q κ z) 2 := by
  dsimp only [directSplitROEnv]
  exact ProbOracleComp.isCostBounded_query_bind (n := 1) fun _ =>
    ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
      OracleComp.IsCostBounded.pure _ 0

/-- Total call budget `2` (0 private coins, 2 external queries) for `directSplitROEnv`. -/
public theorem isQueryBounded_directSplitROEnv {Query Value Msg : Type} [DecidableEq Value]
    (q : ℕ → Query) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (directSplitROEnv (Value := Value) (Msg := Msg) q κ z) 2 := by
  dsimp only [directSplitROEnv]
  have hq0 : OracleComp.IsQueryBounded (queryParty (n := 2) (In := Query) (Out := Value)
      (AdvQ := RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (AdvR := RoutedNetR Value (Option Msg))
      0 (q κ)) 1 := OracleComp.IsCostBounded.query (cost := fun _ => 1) _
  have hq1 : OracleComp.IsQueryBounded (queryParty (n := 2) (In := Query) (Out := Value)
      (AdvQ := RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (AdvR := RoutedNetR Value (Option Msg))
      1 (q κ)) 1 := OracleComp.IsCostBounded.query (cost := fun _ => 1) _
  exact (hq0.bind fun _ => hq1.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- External query budget `1` for `guessROEnv`. -/
public theorem isExtQueryBounded_guessROEnv {Query Value Msg : Type} [DecidableEq Value]
    (q : ℕ → Query) (guess : ℕ → Option Value) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (guessROEnv (Msg := Msg) q guess κ z) 1 := by
  dsimp only [guessROEnv]
  exact ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
    OracleComp.IsCostBounded.pure _ 0

/-- Total call budget `1` (0 private coins, 1 external query) for `guessROEnv`. -/
public theorem isQueryBounded_guessROEnv {Query Value Msg : Type} [DecidableEq Value]
    (q : ℕ → Query) (guess : ℕ → Option Value) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (guessROEnv (Msg := Msg) q guess κ z) 1 := by
  dsimp only [guessROEnv]
  have hq0 : OracleComp.IsQueryBounded (queryParty (n := 2) (In := Query) (Out := Value)
      (AdvQ := RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (AdvR := RoutedNetR Value (Option Msg))
      0 (q κ)) 1 := OracleComp.IsCostBounded.query (cost := fun _ => 1) _
  exact (hq0.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

end Cslib.Crypto.Protocols.UC.RO
