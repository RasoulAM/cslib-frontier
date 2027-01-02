/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBitOTExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfHCom2OTExecCut
import CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment
import CslibFrontier.Crypto.Protocols.UC.HybridFunctionality
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSessionSim
import CslibFrontier.Crypto.Protocols.UC.PPT.MultiSessionSim
import CslibFrontier.Crypto.Protocols.UC.PPT.PairEmbedSim
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Set.Finite.List

/-!
# Tests for ideal functionalities with a private outgoing call port

This test suite exercises `UC.HybridFunctionality` on two concrete 2-party witnesses:

1. **Coin relay (resource swap is visible, growing state, static corruption `C = {1}`):**
   `coinRelay` answers party `0`'s inputs by calling a private coin resource
   `G := netSpec Unit Bool` once, recording the returned bit and incrementing a call counter in its
   state (`CoinRelayState`), and exposing the call counter on its backdoor; party `1`'s inputs
   return `none`. Closing `coinRelay` with `fairCoinResource` (which samples a fresh uniform bit in
   both `init` and `handle`) gives output probability `1 / 2`, while closing it with
   `oneCoinResource` (which always returns `true`) gives output probability `1`. Their
   `UC.advantage` is `1 / 2`, proved via `HybridFunctionality.advantage_close` and a direct
   `SSP.advantage` computation. Additional checks verify that querying party `0` twice advances the
   stored call counter to `2` (observable through the backdoor), that
   `HybridFunctionality.close_polyBounded` yields polynomial budgets for both `oneCoinResource`
   (`p = 1`, `q = 0`) and `fairCoinResource` (`p = 1`, `q = 1`), and that
   `HybridFunctionality.isQueryBounded_closeReduction` bounds the reduction program.
   A `C = {0}` variant (`corruptZero`) further confirms mediated resource access through corrupted
   party activations: `onBackdoor` alone returns only the call count (`0`, giving advantage `0`),
   whereas the adversary's routed `onInput` activation for corrupted party `0` obtains the private
   coin value (advancing the backdoor count to `1` and distinguishing `fairCoinResource` from
   `oneCoinResource` with advantage `1 / 2`).
2. **Round trip on `UC.fcom`:** converting the 2-party commitment ideal functionality `UC.fcom` from
   `CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment` via `IdealFunctionality.toHybrid`
   and `HybridFunctionality.toMachine` recovers `fcom.toProtocol` definitionally, and a full 2-party
   commit-and-open execution yields identical output distributions under both.
3. **External checks for `AuthGMWWordOfHCom2OT`, `HetMultiSessionSim`, and `PairEmbedSim`:**
   exercises `n = 0, 1, 2, 3` (including `n = 3` corrupted majorities `{0, 1}` and `{1, 2}`),
   strict-PPT and `SteadyAdversaryAdmissible` certificates, concrete call-indexed admission and
   `q = 0` rejection, asymptotic emulation of `fAuthGMWWord` and `fAuthGMW`, numeric error bounds at
   `κ = 80`, `hetMultiHybridSim` at `m = 0`, and a broken-protocol advantage-`1` separation witness.
4. **External checks for `AuthGMWWordOfBitOT` and `MultiSessionSim`:** the same checks for the
   bit-OT-only protocol at `n = 0, 1, 2, 3`, `SteadyAdversaryAdmissible.multiHybridSim` for
   every `m`, and a refutation of `Computational.EmulatesOn` for the broken protocol.
5. **External checks for `AuthGMWWordOfBitOTExecCut`:** execution-capped emulation with an
   interactive environment at `n = 1, 2, 3`, including corruption sets that are not downward closed;
   the same refutation; the real-side cap and output laws for an adversary that is not
   `SteadyAdversaryAdmissible`; an adversary and environment that double a control word in every
   round, admitted by the uncapped profiles and rejected by the execution-capped ones; and an
   environment of request cost `0` without a polynomial call bound.
6. **External checks for `AuthGMWWordOfHCom2OTExecCut`:** reuses the shared
   `AuthGMWWordOfHCom2OTTests` fixtures for execution-capped emulation across `n = 1, 2, 3` and all
   static corruption sets (including non-downward-closed sets), exponential capacity `2 ^ κ`, the
   `2 ^ κ`-coin call-bound vs. request-cost separation (accepted by
   `authGMWWordOfHCom2OTExecCutSource` and rejected by `authGMWOfHCom2OTSource`), the
   `forgeAuthGMW3` refutation, the non-steady `storeReplyAdv` checks (including
   `execCap_fAuthGMWWord_compSim_of_cost`), and the `doublingAdv` / `feedbackEnv` separation.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCHybridFunctionality

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

/-! ### Witness 1: Coin relay and resource swap -/

/-- State of the 2-party coin-relay hybrid functionality: the most recent bit returned by the
private resource and the cumulative number of resource calls. -/
private structure CoinRelayState where
  /-- Most recent bit received from the private coin resource. -/
  lastBit : Option Bool
  /-- Total number of resource calls made so far. -/
  calls : ℕ

/-- A 2-party hybrid functionality with a private outgoing coin port `netSpec Unit Bool`: party `0`
queries the resource once, stores the bit and increments `calls`, and returns `some b`; party `1`
returns `none`; the backdoor returns the current call count. -/
private def coinRelay : HybridFunctionality 2 Unit Bool Unit ℕ (netSpec Unit Bool) where
  State := CoinRelayState
  init _ _ := pure { lastBit := none, calls := 0 }
  onInput i _ :=
    if i = 0 then do
      let b ← StateT.lift (ProbOracleComp.query (spec := netSpec Unit Bool) ())
      modify fun s => { lastBit := some b, calls := s.calls + 1 }
      return some b
    else
      return none
  onBackdoor _ := do
    let s ← get
    return s.calls

/-- Closed resource answering every query with a fresh uniform coin (and sampling an initial coin).
-/
private noncomputable def fairCoinResource :
    ℕ → Finset (Fin 2) → Machine OracleSpec.empty (netSpec Unit Bool) :=
  fun _ _ => {
    State := Bool
    init := $ᵗ Bool
    handle _ := StateT.lift (ProbOracleComp.sample ($ᵗ Bool)) }

/-- Closed resource that always answers `true`, making no random draws. -/
private def oneCoinResource :
    ℕ → Finset (Fin 2) → Machine OracleSpec.empty (netSpec Unit Bool) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle _ := pure true }

/-- Corrupted party set `C = {1}`: party `0` is honest and party `1` is corrupted. -/
private abbrev corruptOne : Finset (Fin 2) := {1}

/-- Dummy adversary for `coinRelay`'s routed network port. -/
private abbrev relayDummyAdv :
    ExecAdversary 2 Unit Bool Unit ℕ (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ) :=
  dummyAdversary 2 (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ)

/-- Environment that sends one input to honest party `0` and outputs the returned bit. -/
private def queryPartyZero :
    Environment 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ) :=
  fun _ _ => do
    let r ← ProbOracleComp.query
      (spec := execSpec 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ))
      (Sum.inl (0, ()))
    return r.getD false

/-- Environment that queries honest party `0` twice and then queries the backdoor through the dummy
adversary to check that the call counter has grown to `2`. -/
private def queryTwiceAndCheckCount :
    Environment 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ))
      (Sum.inl (0, ()))
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ))
      (Sum.inl (0, ()))
    let c ← ProbOracleComp.query
      (spec := execSpec 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ))
      (Sum.inr (Sum.inr ()))
    return decide (c = Sum.inr 2)

/-- Environment that queries corrupted party `1` directly (blocked by `corruptRouter`) and checks
that it receives `none`. -/
private def queryCorruptedPartyOne :
    Environment 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ) :=
  fun _ _ => do
    let r ← ProbOracleComp.query
      (spec := execSpec 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ))
      (Sum.inl (1, ()))
    return r.isNone

/-- The resource-swap reduction program for `coinRelay`, `relayDummyAdv`, `C = {1}`, and
`queryPartyZero`. -/
private abbrev coinRelayReduction (κ : ℕ) (z : List Bool) :
    ProbOracleComp (netSpec Unit Bool) Bool :=
  (routeCorrupt corruptOne (coinRelay.toMachine κ corruptOne)).link
    (absorbAdversary corruptOne relayDummyAdv queryPartyZero κ z)

private theorem zero_notMem_corruptOne : (0 : Fin 2) ∉ corruptOne := by decide

private theorem one_mem_corruptOne : (1 : Fin 2) ∈ corruptOne := by decide

private theorem coinRelayReduction_eq_query (κ : ℕ) (z : List Bool) :
    coinRelayReduction κ z = ProbOracleComp.query (spec := netSpec Unit Bool) () := by
  simp only [coinRelayReduction, absorbAdversary, relayDummyAdv, dummyAdversary, liftAdversary,
    Machine.liftRight_id, Machine.link_id]
  simp only [Machine.link, queryPartyZero, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure, routeCorrupt, zero_notMem_corruptOne, ↓reduceIte]
  simp only [coinRelay, HybridFunctionality.toMachine, ↓reduceIte, ProbOracleComp.sample_pure,
    StateT.run_bind, StateT.run_lift, StateT.run_map, StateT.run_modify, pure_bind, bind_pure_comp,
    map_pure, Functor.map_map, Option.getD_some, id_map']

private theorem eval_run_fairCoinResource (κ : ℕ) (z : List Bool) :
    ((fairCoinResource κ corruptOne).run (coinRelayReduction κ z)).eval =
      PMF.uniformOfFintype Bool := by
  rw [coinRelayReduction_eq_query]
  simp only [Machine.run, Machine.link, fairCoinResource, Machine.runFrom_query, StateT.lift,
    StateT.run, Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_map,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_uniform, bind_pure_comp, Functor.map_map,
    PMF.bind_const]
  exact PMF.map_id _

private theorem eval_run_oneCoinResource (κ : ℕ) (z : List Bool) :
    ((oneCoinResource κ corruptOne).run (coinRelayReduction κ z)).eval = PMF.pure true := by
  rw [coinRelayReduction_eq_query]
  simp only [Machine.run, Machine.link, oneCoinResource, Machine.runFrom_query, StateT.run_pure,
    Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_map,
    Machine.closeProgram_pure, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.pure_bind, PMF.pure_map]

/-- With `fairCoinResource`, the coin-relay execution outputs a uniform bit. -/
theorem eval_exec_coinRelay_fair (κ : ℕ) (z : List Bool) :
    (exec (coinRelay.close fairCoinResource) relayDummyAdv corruptOne queryPartyZero κ z).eval =
      PMF.uniformOfFintype Bool := by
  rw [HybridFunctionality.exec_close]
  exact eval_run_fairCoinResource κ z

/-- With `fairCoinResource`, the probability of outputting `true` is `1 / 2`. -/
theorem prob_exec_coinRelay_fair (κ : ℕ) (z : List Bool) :
    Pr[exec (coinRelay.close fairCoinResource) relayDummyAdv corruptOne queryPartyZero κ z] =
      1 / 2 := by
  rw [eval_exec_coinRelay_fair]
  simp [PMF.uniformOfFintype_apply]

/-- With `oneCoinResource`, the coin-relay execution outputs `true` with probability `1`. -/
theorem eval_exec_coinRelay_one (κ : ℕ) (z : List Bool) :
    (exec (coinRelay.close oneCoinResource) relayDummyAdv corruptOne queryPartyZero κ z).eval =
      PMF.pure true := by
  rw [HybridFunctionality.exec_close]
  exact eval_run_oneCoinResource κ z

/-- With `oneCoinResource`, the probability of outputting `true` is `1`. -/
theorem prob_exec_coinRelay_one (κ : ℕ) (z : List Bool) :
    Pr[exec (coinRelay.close oneCoinResource) relayDummyAdv corruptOne queryPartyZero κ z] = 1 := by
  rw [eval_exec_coinRelay_one]
  simp [PMF.pure_apply]

/-- Swapping `fairCoinResource` for `oneCoinResource` gives distinguishing advantage `1 / 2`,
proved via `HybridFunctionality.advantage_close` and a direct `SSP.advantage` computation. -/
theorem advantage_coinRelay_fair_one (κ : ℕ) (z : List Bool) :
    UC.advantage (coinRelay.close fairCoinResource) (coinRelay.close oneCoinResource)
      relayDummyAdv relayDummyAdv corruptOne queryPartyZero κ z = 1 / 2 := by
  rw [HybridFunctionality.advantage_close]
  simp only [SSP.advantage, Experiment.advantage, eval_run_fairCoinResource,
    eval_run_oneCoinResource, Game.advantage_pure_true]
  ext
  simp only [Game.coe_failProbability, PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- Calling honest party `0` twice increments `coinRelay`'s internal call counter to `2`, which is
observable on the backdoor port. -/
theorem eval_exec_coinRelay_grows_state (κ : ℕ) (z : List Bool) :
    (exec (coinRelay.close fairCoinResource) relayDummyAdv corruptOne
      queryTwiceAndCheckCount κ z).eval = PMF.pure true := by
  rw [HybridFunctionality.exec_close]
  simp only [absorbAdversary, relayDummyAdv, dummyAdversary, liftAdversary, Machine.liftRight_id,
    Machine.link_id]
  simp only [Machine.link, queryTwiceAndCheckCount, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure, routeCorrupt, routeNet, zero_notMem_corruptOne, ↓reduceIte,
    StateT.run_map]
  simp only [coinRelay, HybridFunctionality.toMachine, ↓reduceIte, ProbOracleComp.sample_pure,
    StateT.run_bind, StateT.run_lift, StateT.run_map, StateT.run_modify, StateT.run_get, pure_bind,
    bind_pure_comp, map_pure, map_bind, bind_map_left, Functor.map_map, decide_true]
  simp only [Machine.run, Machine.link, fairCoinResource, Machine.runFrom_bind,
    Machine.runFrom_map, Machine.runFrom_query, StateT.lift, StateT.run, bind_pure_comp,
    Functor.map_map, Machine.closeProgram_bind, Machine.closeProgram_sample,
    Machine.closeProgram_map, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_uniform,
    PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map_fst, PMF.bind_const]
  exact PMF.map_const _ _

/-- Querying corrupted party `1` directly through the party port is blocked by `corruptRouter`. -/
theorem eval_exec_coinRelay_corrupt_blocked (κ : ℕ) (z : List Bool) :
    (exec (coinRelay.close fairCoinResource) relayDummyAdv corruptOne
      queryCorruptedPartyOne κ z).eval = PMF.pure true := by
  rw [HybridFunctionality.exec_close]
  simp only [absorbAdversary, relayDummyAdv, dummyAdversary, liftAdversary, Machine.liftRight_id,
    Machine.link_id]
  simp only [Machine.link, queryCorruptedPartyOne, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure, routeCorrupt, one_mem_corruptOne, ↓reduceIte, StateT.run_pure]
  simp only [coinRelay, HybridFunctionality.toMachine, ProbOracleComp.sample_pure, pure_bind,
    Option.isNone_none, map_pure]
  simp only [Machine.run, Machine.link, fairCoinResource, Machine.runFrom_pure, map_pure,
    Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_const]

/-- `coinRelay` makes at most `1` resource call per activation. -/
theorem coinRelay_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (coinRelay.toMachine κ C).IsBounded ((1 : Polynomial ℕ).eval κ) := by
  rw [Polynomial.eval_one]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, _⟩ | _
  · by_cases hi : i = 0
    · subst hi
      simp only [HybridFunctionality.toMachine, coinRelay, ↓reduceIte, bind_pure_comp]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
    · simp only [HybridFunctionality.toMachine, coinRelay, hi, ↓reduceIte]
      exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _

/-- `oneCoinResource` makes `0` calls per activation. -/
theorem oneCoinResource_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (oneCoinResource κ C).IsBounded ((0 : Polynomial ℕ).eval κ) := by
  rw [Polynomial.eval_zero]
  exact ⟨OracleComp.IsCostBounded.pure _ _, fun _ _ => OracleComp.IsCostBounded.pure _ _⟩

/-- `fairCoinResource` makes `1` private coin draw at initialization and per activation. -/
theorem fairCoinResource_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (fairCoinResource κ C).IsBounded ((1 : Polynomial ℕ).eval κ) := by
  rw [Polynomial.eval_one]
  have hunif : ($ᵗ Bool : ProbComp Bool).IsQueryBounded 1 := by
    rw [ProbComp.uniform, ProbComp.unifFin, PFunctor.FreeM.map_eq_map]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (spec := unifSpec) (Fintype.card Bool - 1))
  refine ⟨hunif, fun _ s => ?_⟩
  dsimp only [fairCoinResource] at s ⊢
  rw [StateT.run_lift, bind_pure_comp]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (Machine.isQueryBounded_sample hunif)

/-- `queryPartyZero` makes `1` call in total. -/
theorem queryPartyZero_polyBounded : queryPartyZero.PolyBounded 1 := fun κ z => by
  rw [Polynomial.eval_one]
  simp only [queryPartyZero, bind_pure_comp]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

/-- Budget closure (`close_polyBounded`) with `p = 1` and `q = 0` on `oneCoinResource`, and with
`p = 1` and `q = 1` on `fairCoinResource`, plus the budget of the resource-swap reduction. -/
example (κ : ℕ) (z : List Bool) :
    (coinRelay.close oneCoinResource).PolyBounded (1 * (0 + 1) + 0) ∧
      (coinRelay.close fairCoinResource).PolyBounded (1 * (1 + 1) + 1) ∧
      OracleComp.IsQueryBounded (coinRelayReduction κ z)
        ((1 : Polynomial ℕ).eval κ + (absorbPoly 1 1).eval κ * ((1 : Polynomial ℕ).eval κ + 1)) :=
  ⟨HybridFunctionality.close_polyBounded coinRelay_isBounded oneCoinResource_isBounded,
    HybridFunctionality.close_polyBounded coinRelay_isBounded fairCoinResource_isBounded,
    by
      simpa only [coinRelayReduction, relayDummyAdv] using
        HybridFunctionality.isQueryBounded_closeReduction coinRelay_isBounded
          (dummyAdversary_polyBounded 2 _ _) queryPartyZero_polyBounded corruptOne κ z⟩

/-! #### Corrupted party `0` (`C = {0}`): mediated `onInput` vs `onBackdoor` -/

/-- Corrupted party set `C = {0}`: party `0` (which calls the private coin resource) is corrupted.
-/
private abbrev corruptZero : Finset (Fin 2) := {0}

private theorem zero_mem_corruptZero : (0 : Fin 2) ∈ corruptZero := by decide

/-- Environment that only queries `coinRelay`'s backdoor through the dummy adversary and checks
that it receives the initial call count `0`. -/
private def advQueryBackdoorOnly :
    Environment 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ) :=
  fun _ _ => do
    let c ← ProbOracleComp.query
      (spec := execSpec 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ))
      (Sum.inr (Sum.inr ()))
    return decide (c = Sum.inr 0)

/-- Environment that reads the initial backdoor count (`0`), triggers corrupted party `0`'s
`onInput` through the dummy adversary's routed network port to obtain the private resource's coin,
and verifies that the backdoor count advances to `1` while outputting the obtained coin bit. -/
private def advQueryCorruptZeroAndBackdoor :
    Environment 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ) :=
  fun _ _ => do
    let c0 ← ProbOracleComp.query
      (spec := execSpec 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ))
      (Sum.inr (Sum.inr ()))
    let r ← ProbOracleComp.query
      (spec := execSpec 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ))
      (Sum.inr (Sum.inl (0, ())))
    let c1 ← ProbOracleComp.query
      (spec := execSpec 2 Unit Bool (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool ℕ))
      (Sum.inr (Sum.inr ()))
    return (decide (c0 = Sum.inr 0) && decide (c1 = Sum.inr 1) &&
      match r with | Sum.inl (some b) => b | _ => false)

private theorem advQueryBackdoorOnlyReduction_eq_pure (κ : ℕ) (z : List Bool) :
    (routeCorrupt corruptZero (coinRelay.toMachine κ corruptZero)).link
        (absorbAdversary corruptZero relayDummyAdv advQueryBackdoorOnly κ z) =
      pure true := by
  simp only [absorbAdversary, relayDummyAdv, dummyAdversary, liftAdversary, Machine.liftRight_id,
    Machine.link_id]
  simp only [Machine.link, advQueryBackdoorOnly, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure, routeCorrupt, routeNet, StateT.run_map]
  simp only [coinRelay, HybridFunctionality.toMachine, ProbOracleComp.sample_pure, StateT.run_map,
    StateT.run_get, bind_pure_comp, map_pure, decide_true]

private theorem advQueryCorruptZeroReduction_eq_query (κ : ℕ) (z : List Bool) :
    (routeCorrupt corruptZero (coinRelay.toMachine κ corruptZero)).link
        (absorbAdversary corruptZero relayDummyAdv advQueryCorruptZeroAndBackdoor κ z) =
      ProbOracleComp.query (spec := netSpec Unit Bool) () := by
  simp only [absorbAdversary, relayDummyAdv, dummyAdversary, liftAdversary, Machine.liftRight_id,
    Machine.link_id]
  simp only [Machine.link, advQueryCorruptZeroAndBackdoor, Machine.runFrom_bind,
    Machine.runFrom_query, Machine.runFrom_pure, routeCorrupt, routeNet, zero_mem_corruptZero,
    ↓reduceIte, StateT.run_map]
  simp only [coinRelay, HybridFunctionality.toMachine, ↓reduceIte, ProbOracleComp.sample_pure,
    StateT.run_bind, StateT.run_lift, StateT.run_map, StateT.run_modify, StateT.run_get, pure_bind,
    bind_pure_comp, map_pure, Functor.map_map, decide_true, Bool.true_and, id_map']

/-- With `C = {0}`, querying `coinRelay`'s backdoor alone only returns the call count `0` without
accessing the private resource, giving distinguishing advantage `0` between `fairCoinResource` and
`oneCoinResource`. -/
theorem eval_exec_coinRelay_corruptZero_backdoorOnly (κ : ℕ) (z : List Bool) :
    (exec (coinRelay.close fairCoinResource) relayDummyAdv corruptZero
        advQueryBackdoorOnly κ z).eval = PMF.pure true ∧
      (exec (coinRelay.close oneCoinResource) relayDummyAdv corruptZero
        advQueryBackdoorOnly κ z).eval = PMF.pure true ∧
      UC.advantage (coinRelay.close fairCoinResource) (coinRelay.close oneCoinResource)
        relayDummyAdv relayDummyAdv corruptZero advQueryBackdoorOnly κ z = 0 := by
  have hfair : (exec (coinRelay.close fairCoinResource) relayDummyAdv corruptZero
      advQueryBackdoorOnly κ z).eval = PMF.pure true := by
    rw [HybridFunctionality.exec_close, advQueryBackdoorOnlyReduction_eq_pure]
    simp only [Machine.run, Machine.link, fairCoinResource, Machine.runFrom_pure, map_pure,
      Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_const]
  have hone : (exec (coinRelay.close oneCoinResource) relayDummyAdv corruptZero
      advQueryBackdoorOnly κ z).eval = PMF.pure true := by
    rw [HybridFunctionality.exec_close, advQueryBackdoorOnlyReduction_eq_pure]
    simp only [Machine.run, Machine.link, oneCoinResource, Machine.runFrom_pure, map_pure,
      Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  refine ⟨hfair, hone, ?_⟩
  simp only [UC.advantage, hfair, hone, Game.advantage_self]

/-- With `C = {0}`, the adversary's routed `onInput` activation for corrupted party `0` obtains the
private resource's coin value (advancing the backdoor count from `0` to `1`): it outputs `true`
with probability `1` against `oneCoinResource`, a uniform bit against `fairCoinResource`, and
distinguishes them with advantage `1 / 2`. -/
theorem eval_exec_coinRelay_corruptZero_routedInput (κ : ℕ) (z : List Bool) :
    (exec (coinRelay.close oneCoinResource) relayDummyAdv corruptZero
        advQueryCorruptZeroAndBackdoor κ z).eval = PMF.pure true ∧
      (exec (coinRelay.close fairCoinResource) relayDummyAdv corruptZero
        advQueryCorruptZeroAndBackdoor κ z).eval = PMF.uniformOfFintype Bool ∧
      UC.advantage (coinRelay.close fairCoinResource) (coinRelay.close oneCoinResource)
        relayDummyAdv relayDummyAdv corruptZero advQueryCorruptZeroAndBackdoor κ z = 1 / 2 := by
  have hone : (exec (coinRelay.close oneCoinResource) relayDummyAdv corruptZero
      advQueryCorruptZeroAndBackdoor κ z).eval = PMF.pure true := by
    rw [HybridFunctionality.exec_close, advQueryCorruptZeroReduction_eq_query]
    simp only [Machine.run, Machine.link, oneCoinResource, Machine.runFrom_query, StateT.run_pure,
      Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_map,
      Machine.closeProgram_pure, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.pure_bind, PMF.pure_map]
  have hfair : (exec (coinRelay.close fairCoinResource) relayDummyAdv corruptZero
      advQueryCorruptZeroAndBackdoor κ z).eval = PMF.uniformOfFintype Bool := by
    rw [HybridFunctionality.exec_close, advQueryCorruptZeroReduction_eq_query]
    simp only [Machine.run, Machine.link, fairCoinResource, Machine.runFrom_query, StateT.lift,
      StateT.run, Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_map,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_uniform, bind_pure_comp,
      Functor.map_map, PMF.bind_const]
    exact PMF.map_id _
  refine ⟨hone, hfair, ?_⟩
  simp only [UC.advantage, hfair, hone, Game.advantage_pure_true]
  ext
  simp only [Game.coe_failProbability, PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-! ### Witness 2: Round trip on the 2-party commitment functionality `UC.fcom` -/

/-- Converting `UC.fcom` to a hybrid functionality and back to a machine recovers `fcom.toProtocol`
definitionally. -/
theorem fcom_toHybrid_toMachine (κ : ℕ) (C : Finset (Fin 2)) :
    fcom.toHybrid.toMachine κ C = fcom.toProtocol κ C := by
  simp

/-- Executing `fcom.toHybrid.toMachine` agrees with executing `fcom.toProtocol` for every
adversary, corruption set, and environment. -/
theorem exec_fcom_toHybrid_eq {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (fun κ C => fcom.toHybrid.toMachine κ C) A C Z κ z).eval =
      (exec fcom.toProtocol A C Z κ z).eval := by
  simp

/-- Dummy adversary for `fcom`'s routed network port. -/
abbrev fcomDummyAdv :
    ExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor (Option CommitmentOutput)
      (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
      (RoutedNetR CommitmentOutput (Option CommitmentOutput)) :=
  dummyAdversary 2 _ _

/-- A 2-party environment for `fcom`: committer `0` commits to `b`, the dummy adversary delivers
the commitment receipt, committer `0` opens, the dummy adversary delivers the opening, and receiver
`1` polls and checks that it received `some (.opened b)`. -/
def commitAndOpenEnv (b : Bool) :
    Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
      (RoutedNetR CommitmentOutput (Option CommitmentOutput)) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
        (RoutedNetR CommitmentOutput (Option CommitmentOutput)))
      (Sum.inl (0, .commit b))
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
        (RoutedNetR CommitmentOutput (Option CommitmentOutput)))
      (Sum.inr (Sum.inr .deliverCommit))
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
        (RoutedNetR CommitmentOutput (Option CommitmentOutput)))
      (Sum.inl (0, .openCom))
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
        (RoutedNetR CommitmentOutput (Option CommitmentOutput)))
      (Sum.inr (Sum.inr .deliverOpen))
    let out ← ProbOracleComp.query
      (spec := execSpec 2 CommitmentInput CommitmentOutput
        (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
        (RoutedNetR CommitmentOutput (Option CommitmentOutput)))
      (Sum.inl (1, .query))
    return decide (out = some (.opened b))

/-- Under both `fcom.toProtocol` and `fcom.toHybrid.toMachine`, the honest commit-and-open
environment sees the committed bit `b` with probability `1`. -/
theorem eval_exec_fcom_toHybrid_commitAndOpen (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (fun κ C => fcom.toHybrid.toMachine κ C) fcomDummyAdv ∅ (commitAndOpenEnv b) κ z).eval =
      PMF.pure true ∧
    (exec fcom.toProtocol fcomDummyAdv ∅ (commitAndOpenEnv b) κ z).eval = PMF.pure true := by
  have h : (exec fcom.toProtocol fcomDummyAdv ∅ (commitAndOpenEnv b) κ z).eval =
      PMF.pure true := by
    simp only [exec_dummyAdversary, Machine.run, Machine.link, commitAndOpenEnv,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, corruptRouter, routeNet,
      Finset.notMem_empty, ↓reduceIte, StateT.run_map]
    simp only [fcom, fcomVal, IdealFunctionality.toProtocol, ValComState.committed,
      ValComState.receiverView, ValComState.applyOpen, ValComState.applyDeliverCommit,
      ValComState.applyDeliverOpen, ValComState.stepInput, ValComState.stepBackdoor,
      Fin.zero_ne_one.symm, ↓reduceIte, StateT.run, ProbOracleComp.sample_pure, bind_pure_comp,
      Bool.and_self, decide_true, map_pure, Machine.closeProgram_pure, ProbComp.eval_pure]
  exact ⟨by simpa only [IdealFunctionality.toHybrid_toMachine] using h, h⟩

end CslibFrontierTests.Crypto.UCHybridFunctionality

/-!
### External tests for `AuthGMWWordOfHCom2OT`, `HetMultiSessionSim`, and `PairEmbedSim`
-/

namespace CslibFrontierTests.Crypto.AuthGMWWordOfHCom2OTTests

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

private def linCap (κ : ℕ) : ℕ := κ + 2

private theorem computable_linCap : ComputableInPolyTime linCap encUnary encNat := by
  unfold linCap
  realize_ppt

private theorem polyBounded_linCap : PolynomiallyBounded linCap := by
  unfold linCap
  fun_prop

private def unaryDraw : Computational.Sampler := fun k => pure (encUnary k)

private theorem isPPTOn_unaryDraw : IsPPTOn encUnary encBits unaryDraw :=
  (show ComputableInPolyTime encUnary encUnary encBits by realize_ppt).isPPTOn

/-- Interactive one-query environment polling party `i` on `AuthGMWInput.queryOpen 0` and returning
whether the reply is `some (.opened true)`. -/
private def queryOpenEnv (n : ℕ) (i : Fin n) {Q R : Type} :
    Environment n (AuthGMWInput n) AuthGMWOutput Q R :=
  fun _ _ =>
    (fun out : Option AuthGMWOutput => decide (out = some (.opened true))) <$>
      ProbOracleComp.query
        (spec := execSpec n (AuthGMWInput n) AuthGMWOutput Q R)
        (Sum.inl (i, .queryOpen 0))

private theorem isPPT_queryOpenEnv (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    {port : WordPort Q R} : (queryOpenEnv n i).IsPPT (authGMWPartyPort n) port := by
  let iE := WordInterface.exec (authGMWPartyPort n) port
  let target : List Bool := (authGMWPartyPort n).reply (some (.opened true))
  have hq := iE.isOraclePPTOn_lowerWith_query (input := encEnvParam)
    (query := fun _ => .inl (i, .queryOpen 0)) (limit := fun e => e.replyBound)
    (.const (encOut := encFinite iE.Channel) (.inl ())) (.const _) (by realize_ppt)
  refine (hq.map_with (f := fun _ w => decide (w = target)) (by realize_ppt)).of_eq fun e => ?_
  dsimp only [queryOpenEnv]
  rw [ProbOracleComp.lowerWith_map, Functor.map_map]
  exact congrArg (· <$> _) (funext fun r =>
    decide_eq_decide.mpr (authGMWPartyPort n).reply.injective.eq_iff)

private theorem isQueryBounded_queryOpenEnv (n : ℕ) (i : Fin n) (C : Finset (Fin n))
    {Q R : Type} (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded
      (absorbAdversary C (dummyAdversary n Q R) (queryOpenEnv n i) κ z) 1 := by
  rw [absorbAdversary_dummy]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

private theorem not_tester_zero_queryOpenEnv (n : ℕ) [NeZero n] (i : Fin n) (C : Finset (Fin n))
    (hnot : ¬ ∀ a b : Fin n, a < b → b ∈ C → a ∈ C) (κ : ℕ) :
    ¬ (authGMWOfHCom2OTCallSource n (authGMWOfHCom2OTRealNetPort n)).tester κ 0
      (dummyAdversary n (AuthGMWOfHCom2OTRealQ n) (AuthGMWOfHCom2OTRealR n))
      C (queryOpenEnv n i) unaryDraw := by
  rintro (hC | hq)
  · exact hnot hC
  · have h0 := hq (encUnary κ) (by simp [unaryDraw])
    rw [absorbAdversary_dummy] at h0
    exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp
      ((OracleComp.isCostBounded_map_iff _ _ _).mp h0)).1 (by decide)

private theorem certs_and_emulation_at (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    let port := authGMWOfHCom2OTRealNetPort n
    let D := dummyAdversary n (AuthGMWOfHCom2OTRealQ n) (AuthGMWOfHCom2OTRealR n)
    (authGMWWordProtocolOfHCom2OT n linCap).IsPPT
        (authGMWPartyPort n) (authGMWOfHCom2OTCompNetPort n) ∧
      SteadyAdversaryAdmissible (authGMWIdealNetPort n) (authGMWRealNetPort n)
        (authGMWSimWord n linCap) ∧
      SteadyAdversaryAdmissible (authGMWOfHCom2RealNetPort n) port
        (authGMWWordTailSimOfHCom2OT n linCap) ∧
      SteadyAdversaryAdmissible (authGMWIdealNetPort n) port
        (authGMWWordSimOfHCom2OT n linCap) ∧
      (authGMWWordSimOfHCom2OT n linCap).IsPPT (authGMWIdealNetPort n) port ∧
      (compSim (authGMWWordSimOfHCom2OT n linCap) D).IsPPT (authGMWIdealNetPort n) port ∧
      (authGMWOfHCom2OTSource n port).Eligible port D ∧
      Computational.ConcreteEmulates
        (authGMWOfHCom2OTCallSource n control) (authGMWWordCallTarget n control)
        (authGMWWordProtocolOfHCom2OT n linCap) (fAuthGMWWord n linCap).toProtocol
        (fun _ q => q) (authGMWOfHCom2OTErr n linCap) ∧
      Computational.EmulatesOn (authGMWPartyPort n) control
        (authGMWOfHCom2OTSource n control) (authGMWWordTarget n Q R)
        (authGMWWordProtocolOfHCom2OT n linCap) (fAuthGMWWord n linCap).toProtocol ∧
      Computational.EmulatesOn (authGMWPartyPort n) control
        (authGMWOfHCom2OTSource n control) (authGMWWordTarget n Q R)
        (authGMWWordProtocolOfHCom2OT n linCap) (fAuthGMW n linCap).toProtocol ∧
      Negligible (fun κ => authGMWOfHCom2OTErr n linCap κ (κ + 1)) :=
  ⟨authGMWWordProtocolOfHCom2OT_isPPT n computable_linCap,
    steadyAdversaryAdmissible_authGMWSimWord n computable_linCap,
    steadyAdversaryAdmissible_authGMWWordTailSimOfHCom2OT n computable_linCap,
    steadyAdversaryAdmissible_authGMWWordSimOfHCom2OT n computable_linCap,
    authGMWWordSimOfHCom2OT_isPPT n computable_linCap,
    isPPT_compSim_authGMWWordSimOfHCom2OT n computable_linCap
      (authGMWOfHCom2OTSource_eligible_dummy n).2,
    authGMWOfHCom2OTSource_eligible_dummy n,
    authGMWWordOfHCom2OT_concreteEmulates_of_syncBarrier n computable_linCap control,
    authGMWWordOfHCom2OT_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier
      n computable_linCap polyBounded_linCap control,
    authGMWWordOfHCom2OT_emulatesOn_admissible_of_syncBarrier
      n computable_linCap polyBounded_linCap control,
    negligible_authGMWOfHCom2OTErr n polyBounded_linCap (by fun_prop)⟩

private theorem closed_callBounded_check (n : ℕ) [NeZero n] (i : Fin n) (C : Finset (Fin n))
    (hnot : ¬ ∀ a b : Fin n, a < b → b ∈ C → a ∈ C) :
    let port := authGMWOfHCom2OTRealNetPort n
    let D := dummyAdversary n (AuthGMWOfHCom2OTRealQ n) (AuthGMWOfHCom2OTRealR n)
    let Z := queryOpenEnv n i
    ¬ (authGMWOfHCom2OTCallSource n port).tester 80 0 D C Z unaryDraw ∧
      (authGMWOfHCom2OTCallSource n port).tester 80 1 D C Z unaryDraw ∧
      Game.advantage
        (Computational.sampled (exec (authGMWWordProtocolOfHCom2OT n linCap) D C Z) unaryDraw 80)
        (Computational.sampled (exec (fAuthGMWWord n linCap).toProtocol
          (compSim (authGMWWordSimOfHCom2OT n linCap) D) C Z) unaryDraw 80) ≤
        authGMWOfHCom2OTErr n linCap 80 1 ∧
      Negligible (fun k => Game.advantage
        (Computational.sampled (exec (authGMWWordProtocolOfHCom2OT n linCap) D C Z) unaryDraw k)
        (Computational.sampled (exec (fAuthGMWWord n linCap).toProtocol
          (authGMWWordSimOfHCom2OT n linCap) C Z) unaryDraw k)) ∧
      (∃ S, (authGMWWordTarget n (AuthGMWOfHCom2OTRealQ n) (AuthGMWOfHCom2OTRealR n)).Eligible
          port S ∧
        Negligible (fun k => Game.advantage
          (Computational.sampled (exec (authGMWWordProtocolOfHCom2OT n linCap) D C Z) unaryDraw k)
          (Computational.sampled (exec (fAuthGMW n linCap).toProtocol S C Z) unaryDraw k))) := by
  intro port D Z
  have hq1 : (authGMWOfHCom2OTCallSource n port).tester 80 1 D C Z unaryDraw :=
    .inr fun z _ => isQueryBounded_queryOpenEnv n i C 80 z
  have htest : (authGMWOfHCom2OTSource n port).Tests (authGMWPartyPort n) port D C Z :=
    ⟨isPPT_queryOpenEnv n i, .inr ⟨1, fun κ z => by
      simpa only [Polynomial.eval_one] using isQueryBounded_queryOpenEnv n i C κ z⟩⟩
  have wD := authGMWWordOfHCom2OTDummyWitness_of_syncBarrier n computable_linCap polyBounded_linCap
  obtain ⟨S, w⟩ := authGMWWordOfHCom2OT_emulatesOn_admissible_of_syncBarrier
    n computable_linCap polyBounded_linCap port D (authGMWOfHCom2OTSource_eligible_dummy n)
  exact ⟨not_tester_zero_queryOpenEnv n i C hnot 80, hq1,
    (authGMWWordOfHCom2OT_concreteWitness_of_syncBarrier n computable_linCap port
      (authGMWOfHCom2OTSource_eligible_dummy n)).bound 80 1 C Z unaryDraw hq1,
    wD.close C Z htest unaryDraw isPPTOn_unaryDraw,
    ⟨S, w.eligible, w.close C Z htest unaryDraw isPPTOn_unaryDraw⟩⟩

-- Concrete `n = 1, 2, 3` strict-PPT, steadiness, emulation, and negligibility instantiations over
-- an arbitrary control port.
private example {Q R : Type} (control : WordPort Q R) :=
  And.intro (certs_and_emulation_at 1 control)
    (And.intro (certs_and_emulation_at 2 control) (certs_and_emulation_at 3 control))

-- Two-party (`n = 2`) coverage across all four corruption sets (`∅`, `{0}`, `{1}`, `{0, 1}`) and
-- nontrivial numeric error bound `0 < err < 1` at `κ = 80, q = 1`.
private example {Q R : Type}
    (A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ 2) (AuthGMWOfHCom2OTCompNetR 2) Q R)
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R) (κ : ℕ) (z : List Bool) :
    (0 < authGMWOfHCom2OTErr 2 linCap 80 1 ∧ authGMWOfHCom2OTErr 2 linCap 80 1 < 1) ∧
      (∀ C : Finset (Fin 2), C ∈ ([∅, {0}, {0, 1}] : List (Finset (Fin 2))) →
        advantage (authGMWWordProtocolOfHCom2OT 2 linCap) (fAuthGMWWord 2 linCap).toProtocol A
            (compSim (authGMWWordSimOfHCom2OT 2 linCap) A) C Z κ z ≤
          authGMWOfHCom2OTBaseErr 2 linCap κ ∧
        (authGMWOfHCom2OTCallSource 2 (authGMWOfHCom2OTRealNetPort 2)).tester 80 0
          (dummyAdversary 2 _ _) C (queryOpenEnv 2 1) unaryDraw) ∧
      ¬ (authGMWOfHCom2OTCallSource 2 (authGMWOfHCom2OTRealNetPort 2)).tester 80 0
        (dummyAdversary 2 _ _) {1} (queryOpenEnv 2 0) unaryDraw ∧
      (authGMWOfHCom2OTCallSource 2 (authGMWOfHCom2OTRealNetPort 2)).tester 80 1
        (dummyAdversary 2 _ _) {1} (queryOpenEnv 2 0) unaryDraw := by
  have hpc : pairCount 2 = 1 := by decide
  obtain ⟨h1_no, h1_yes, _, _, _⟩ := closed_callBounded_check 2 0 {1} (by decide)
  refine ⟨?_, fun C hC => ?_, h1_no, h1_yes⟩
  · norm_num [authGMWOfHCom2OTErr, authGMWOfHCom2OTBaseErr, authGMWOfHCom2OTCalls, hpc,
      hComMulOfHCom2Err, hComMulOTErr, hComMulOTCalls, authGMWWordErr, authGMWPairCap,
      authGMWMultiCap, mpGMWPairStride, mpGMWMultiStride, authGMWHybridBudget, ucAbsorbBound,
      linCap, mulExtCap, mulSlotStride, mulCheckReps, mulOTLen]
  · have hdown : ∀ a b : Fin 2, a < b → b ∈ C → a ∈ C := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl <;> decide
    exact ⟨advantage_authGMWWordProtocolOfHCom2OT_compSim_le_of_exact 2 linCap A hdown Z κ z,
      .inl hdown⟩

-- Nontrivial numeric error bound `0 < err < 1` for `n = 3` at `κ = 80, q = 1`.
private example :
    0 < authGMWOfHCom2OTErr 3 linCap 80 1 ∧ authGMWOfHCom2OTErr 3 linCap 80 1 < 1 := by
  have hpc : pairCount 3 = 3 := by decide
  norm_num [authGMWOfHCom2OTErr, authGMWOfHCom2OTBaseErr, authGMWOfHCom2OTCalls, hpc,
    hComMulOfHCom2Err, hComMulOTErr, hComMulOTCalls, authGMWWordErr, authGMWPairCap,
    authGMWMultiCap, mpGMWPairStride, mpGMWMultiStride, authGMWHybridBudget, ucAbsorbBound,
    linCap, mulExtCap, mulSlotStride, mulCheckReps, mulOTLen]

-- Three-party (`n = 3`) downward-closed corruption sets `∅`, `{0}`, corrupted majority `{0, 1}`,
-- and `Finset.univ`: exact-OT unbounded-adversary/environment bounds, plus `q = 0` admission and
-- closed asymptotic emulation at `{0, 1}` (polling honest party `2`).
private example {Q R : Type}
    (A : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ 3) (AuthGMWOfHCom2OTCompNetR 3) Q R)
    (Z : Environment 3 (AuthGMWInput 3) AuthGMWOutput Q R)
    (ZD : Environment 3 (AuthGMWInput 3) AuthGMWOutput
      (AuthGMWOfHCom2OTRealQ 3) (AuthGMWOfHCom2OTRealR 3))
    (κ : ℕ) (z : List Bool) :
    (∀ C : Finset (Fin 3), C ∈ ([∅, {0}, {0, 1}, Finset.univ] : List (Finset (Fin 3))) →
      advantage (authGMWWordProtocolOfHCom2OT 3 linCap) (fAuthGMWWord 3 linCap).toProtocol A
          (compSim (authGMWWordSimOfHCom2OT 3 linCap) A) C Z κ z ≤
        authGMWOfHCom2OTBaseErr 3 linCap κ ∧
      advantage (authGMWWordProtocolOfHCom2OT 3 linCap) (authGMWWordProtocolOfHCom2 3 linCap)
          (dummyAdversary 3 (AuthGMWOfHCom2OTRealQ 3) (AuthGMWOfHCom2OTRealR 3))
          (authGMWWordTailSimOfHCom2OT 3 linCap) C ZD κ z ≤
        (pairCount 3 : ℝ≥0) * hComMulOfHCom2Err (authGMWPairCap linCap) κ) ∧
    (authGMWOfHCom2OTCallSource 3 (authGMWOfHCom2OTRealNetPort 3)).tester 80 0
      (dummyAdversary 3 (AuthGMWOfHCom2OTRealQ 3) (AuthGMWOfHCom2OTRealR 3))
      {0, 1} (queryOpenEnv 3 2) unaryDraw ∧
    Negligible (fun k => Game.advantage
      (Computational.sampled
        (exec (authGMWWordProtocolOfHCom2OT 3 linCap)
          (dummyAdversary 3 (AuthGMWOfHCom2OTRealQ 3) (AuthGMWOfHCom2OTRealR 3))
          {0, 1} (queryOpenEnv 3 2)) unaryDraw k)
      (Computational.sampled
        (exec (fAuthGMWWord 3 linCap).toProtocol (authGMWWordSimOfHCom2OT 3 linCap) {0, 1}
          (queryOpenEnv 3 2)) unaryDraw k)) := by
  have h01 : ∀ a b : Fin 3, a < b → b ∈ ({0, 1} : Finset (Fin 3)) →
      a ∈ ({0, 1} : Finset (Fin 3)) := by decide
  have wD := authGMWWordOfHCom2OTDummyWitness_of_syncBarrier 3 computable_linCap polyBounded_linCap
  refine ⟨fun C hC => ?_, .inl h01,
    wD.close {0, 1} (queryOpenEnv 3 2) ⟨isPPT_queryOpenEnv 3 2, .inl h01⟩
      unaryDraw isPPTOn_unaryDraw⟩
  have hdown : ∀ a b : Fin 3, a < b → b ∈ C → a ∈ C := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl <;> decide
  exact ⟨advantage_authGMWWordProtocolOfHCom2OT_compSim_le_of_exact 3 linCap A hdown Z κ z,
    advantage_authGMWWordProtocolOfHCom2OT_tailSim_le_of_exact 3 linCap hdown ZD κ z⟩

-- Three-party (`n = 3`) non-downward-closed corruption sets `{1}` and corrupted majority `{1, 2}`
-- (polling honest party `0`): rejected at `q = 0`, admitted at `q = 1`, concrete bound at `κ = 80`,
-- and closed asymptotic emulation of both `fAuthGMWWord` and `fAuthGMW`.
private example :=
  And.intro
    (closed_callBounded_check 3 0 {1} fun h => absurd (h 0 1 (by decide) (by simp)) (by simp))
    (closed_callBounded_check 3 0 {1, 2} fun h => absurd (h 0 1 (by decide) (by simp)) (by simp))

-- Error boundaries (`n = 0`, `n = 1` at `cap = 0`, and `n = 2` positivity at `cap = 0`),
-- `hetMultiHybridSim` at `m = 0`, and `n = 3` embedding checks
-- (`SteadyAdversaryAdmissible.embedDummySim`, `embedDummySim_polyBounded`, and
-- `restrictPairEnv_isQueryBounded`).
private example {Q R : Type}
    (A₀ : ExecAdversary 0 (AuthGMWInput 0) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ 0) (AuthGMWOfHCom2OTCompNetR 0) Q R)
    (Z₀ : Environment 0 (AuthGMWInput 0) AuthGMWOutput Q R)
    (A₁ : ExecAdversary 1 (AuthGMWInput 1) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ 1) (AuthGMWOfHCom2OTCompNetR 1) Q R)
    (Z₁ : Environment 1 (AuthGMWInput 1) AuthGMWOutput Q R)
    (C₁ : Finset (Fin 1)) (κ q : ℕ) (z : List Bool) :
    authGMWOfHCom2OTErr 0 linCap κ q = 0 ∧
      advantage (authGMWWordProtocolOfHCom2OT 0 linCap) (fAuthGMWWord 0 linCap).toProtocol A₀
        (compSim (authGMWWordSimOfHCom2OT 0 linCap) A₀) ∅ Z₀ κ z = 0 ∧
      authGMWOfHCom2OTErr 1 (fun _ => 0) κ q = 0 ∧
      advantage (authGMWWordProtocolOfHCom2OT 1 fun _ => 0)
        (fAuthGMWWord 1 fun _ => 0).toProtocol A₁
        (compSim (authGMWWordSimOfHCom2OT 1 fun _ => 0) A₁) C₁ Z₁ κ z = 0 ∧
      0 < authGMWOfHCom2OTBaseErr 2 (fun _ => 0) 0 ∧
      (hetMultiHybridSim (m := 0) (n := 1) (In := AuthGMWInput 1) (Out := AuthGMWOutput)
        (NetQ := AuthGMWNetQ 1) (NetR := AuthGMWNetR)
        (SubIn := Fin.elim0) (SubOut := Fin.elim0) (NQ₁ := Fin.elim0) (NR₁ := Fin.elim0)
        (NQ₂ := Fin.elim0) (NR₂ := Fin.elim0) (fun j => j.elim0)).IsPPT
        ((authGMWPartyPort 1).sum ((authGMWNetPort 1).hetMultiNet fun i =>
          (Fin.elim0 i : WordPort _ _).sum (Fin.elim0 i)))
        ((authGMWPartyPort 1).sum ((authGMWNetPort 1).hetMultiNet fun i =>
          (Fin.elim0 i : WordPort _ _).sum (Fin.elim0 i))) ∧
      SteadyAdversaryAdmissible
        ((authGMWPartyPort 1).sum ((authGMWNetPort 1).hetMultiNet fun i =>
          (Fin.elim0 i : WordPort _ _).sum (Fin.elim0 i)))
        ((authGMWPartyPort 1).sum ((authGMWNetPort 1).hetMultiNet fun i =>
          (Fin.elim0 i : WordPort _ _).sum (Fin.elim0 i)))
        (hetMultiHybridSim (m := 0) (n := 1) (In := AuthGMWInput 1) (Out := AuthGMWOutput)
          (NetQ := AuthGMWNetQ 1) (NetR := AuthGMWNetR)
          (SubIn := Fin.elim0) (SubOut := Fin.elim0) (NQ₁ := Fin.elim0) (NR₁ := Fin.elim0)
          (NQ₂ := Fin.elim0) (NR₂ := Fin.elim0) (fun j => j.elim0)) ∧
      SteadyAdversaryAdmissible
        ((WordPort.party (n := 3) hcomMulIn).sum hcomMulBackPort)
        ((WordPort.party (n := 3) hcomMulIn).sum hcomMulBackPort)
        (embedDummySim (0 : Fin 3) 2 (by decide)
          (dummyAdversary 2 (RoutedNetQ 2 HComMulInput HComMulBackdoor)
            (RoutedNetR HComMulOutput HComMulBackR))) ∧
      (embedDummySim (0 : Fin 3) 2 (by decide)
          (dummyAdversary 2 (RoutedNetQ 2 HComMulInput HComMulBackdoor)
            (RoutedNetR HComMulOutput HComMulBackR))).PolyBounded 1 ∧
      (∀ (ZE : Environment 3 (AuthGMWInput 3) AuthGMWOutput
          (AuthGMWOfHCom2OTRealQ 3) (AuthGMWOfHCom2OTRealR 3)) (qZ : ℕ),
          OracleComp.IsQueryBounded (ZE κ z) qZ →
          OracleComp.IsQueryBounded (restrictPairEnv (0 : Fin 3) 2 (by decide) ZE κ z) qZ) := by
  have hpc0 : pairCount 0 = 0 := by decide
  have hpc1 : pairCount 1 = 0 := by decide
  have hpc2 : pairCount 2 = 1 := by decide
  refine ⟨by simp [authGMWOfHCom2OTErr, authGMWOfHCom2OTBaseErr, authGMWWordErr, hpc0],
    nonpos_iff_eq_zero.mp ((advantage_authGMWWordProtocolOfHCom2OT_compSim_le_of_exact 0 linCap A₀
      (fun i => i.elim0) Z₀ κ z).trans_eq
        (by simp [authGMWOfHCom2OTBaseErr, authGMWWordErr, hpc0])),
    by simp [authGMWOfHCom2OTErr, authGMWOfHCom2OTBaseErr, authGMWMultiCap, authGMWWordErr, hpc1],
    nonpos_iff_eq_zero.mp ((advantage_authGMWWordProtocolOfHCom2OT_compSim_le_of_exact 1 _ A₁
      (fun i j hij => by omega) Z₁ κ z).trans_eq
        (by simp [authGMWOfHCom2OTBaseErr, authGMWMultiCap, authGMWWordErr, hpc1])),
    by norm_num [authGMWOfHCom2OTBaseErr, hpc2, hComMulOfHCom2Err, authGMWPairCap, authGMWMultiCap,
      authGMWWordErr, mulExtCap, mulSlotStride, mulCheckReps, mulOTLen],
    Adversary.IsPPT.hetMultiHybridSim (authGMWPartyPort 1) (authGMWNetPort 1)
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0),
    SteadyAdversaryAdmissible.hetMultiHybridSim (authGMWPartyPort 1) (authGMWNetPort 1)
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0),
    (steadyAdversaryAdmissible_dummy 2 hcomMulIdealNetPort).embedDummySim
      hcomMulIn 0 2 (by decide),
    embedDummySim_polyBounded (0 : Fin 3) 2 (by decide) (dummyAdversary_polyBounded 2 _ _),
    fun _ _ hZE => restrictPairEnv_isQueryBounded (0 : Fin 3) 2 (by decide) hZE⟩

/-- Trivially broken 3-party protocol that unconditionally answers every party activation with
`some (.opened true)` without any committed or opened wire. -/
private def forgeAuthGMW3 {NQ NR : Type} :
    Protocol 3 (AuthGMWInput 3) AuthGMWOutput NQ (AuthGMWNetR ⊕ NR) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun
        | .inl _ => pure (some (.opened true))
        | .inr _ => pure (.inl .ack) }

/-- For every corruption set `C` leaving party `i` honest and every (even unbounded) ideal-world
simulator `S`, `queryOpenEnv 3 i` outputs `true` against `forgeAuthGMW3` with `dummyAdversary` and
`false` against `fAuthGMWWord 3 linCap` with `S`. -/
private theorem eval_forgeAuthGMW3_separates {NQ NR : Type} (C : Finset (Fin 3)) {i : Fin 3}
    (hi : i ∉ C)
    (S : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWBackQ 3) (AuthGMWBackR 3)
      (RoutedNetQ 3 (AuthGMWInput 3) NQ) (RoutedNetR AuthGMWOutput (AuthGMWNetR ⊕ NR)))
    (κ : ℕ) (z : List Bool) :
    (exec (forgeAuthGMW3 (NQ := NQ) (NR := NR)) (dummyAdversary 3 _ _) C
        (queryOpenEnv 3 i) κ z).eval = PMF.pure true ∧
      (exec (fAuthGMWWord 3 linCap).toProtocol S C (queryOpenEnv 3 i) κ z).eval =
        PMF.pure false := by
  constructor
  · let MF := corruptRouter C (forgeAuthGMW3 (NQ := NQ) (NR := NR) κ C)
    let u₀ : MF.State := ()
    have hs : (MF.handle (.inl (i, .queryOpen 0))).run u₀ = pure (some (.opened true), u₀) :=
      congrFun (congrArg StateT.run
        (corruptRouter_handle_inl_of_notMem C (forgeAuthGMW3 (NQ := NQ) (NR := NR) κ C) hi
          (.queryOpen 0))) ()
    rw [exec_dummyAdversary]
    change (MF.run (queryOpenEnv 3 i κ z)).eval = PMF.pure true
    rw [Machine.eval_run_eq_bind_closeEval,
      show MF.init.eval = PMF.pure u₀ from ProbComp.eval_pure _, PMF.pure_bind]
    dsimp only [queryOpenEnv]
    rw [← bind_pure_comp, Machine.runFrom_bind, Machine.runFrom_query, hs, pure_bind,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map, decide_eq_true rfl]
  · rw [eval_exec_fAuthGMWWord_eq]
    let MI := execMachine (fAuthGMW 3 linCap).toProtocol S κ C
    let s₀ : AuthGMWState 3 := { cap := linCap κ, canAbort := decide C.Nonempty }
    let mk (sA : (S κ C).State) : MI.State := (sA, s₀)
    have hinit : MI.init.eval = (S κ C).init.eval.map mk := by
      change (pure s₀ >>= fun sP => (S κ C).init >>= fun sA => pure (sA, sP)).eval = _
      rw [pure_bind, ProbComp.eval_bind]
      simp only [ProbComp.eval_pure]
      rfl
    change (MI.run (queryOpenEnv 3 i κ z)).eval = PMF.pure false
    rw [Machine.eval_run_eq_bind_closeEval, hinit, PMF.bind_map]
    refine Eq.trans (congrArg (PMF.bind (S κ C).init.eval) (funext fun sA => ?_))
      (PMF.bind_const _ _)
    have hs : (MI.handle (.inl (i, .queryOpen 0))).run (mk sA) = pure (none, mk sA) := by
      refine (execMachine_handle_inl_of_notMem (fAuthGMW 3 linCap).toProtocol S κ C hi
        (.queryOpen 0) (mk sA)).trans ?_
      change (fun p : Option AuthGMWOutput × AuthGMWState 3 => (p.1, (sA, p.2))) <$>
        ProbOracleComp.sample (pure (s₀.onInput i (.queryOpen 0))) = _
      have hnone : s₀.onInput i (.queryOpen 0) = (none, s₀) := by
        simp [AuthGMWState.onInput, s₀]
      rw [hnone, ProbOracleComp.sample_pure, map_pure]
      rfl
    dsimp only [Function.comp_apply, queryOpenEnv]
    rw [← bind_pure_comp, Machine.runFrom_bind, Machine.runFrom_query, hs, pure_bind,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    rfl

/-- Negative separation witness: for every corruption set `C` leaving party `i` honest and every
(even unbounded) ideal-world simulator `S`, the eligible pair `(dummyAdversary, queryOpenEnv 3 i)`
distinguishes `forgeAuthGMW3` from `fAuthGMWWord 3 linCap` with advantage `1`. -/
private theorem advantage_forgeAuthGMW3_eq_one (C : Finset (Fin 3)) {i : Fin 3} (hi : i ∉ C)
    (S : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWBackQ 3) (AuthGMWBackR 3)
      (AuthGMWOfHCom2OTRealQ 3) (AuthGMWOfHCom2OTRealR 3)) (κ : ℕ) (z : List Bool) :
    let port := authGMWOfHCom2OTRealNetPort 3
    let D := dummyAdversary 3 (AuthGMWOfHCom2OTRealQ 3) (AuthGMWOfHCom2OTRealR 3)
    (authGMWOfHCom2OTSource 3 port).Tests (authGMWPartyPort 3) port D C (queryOpenEnv 3 i) ∧
      advantage forgeAuthGMW3 (fAuthGMWWord 3 linCap).toProtocol
        D S C (queryOpenEnv 3 i) κ z = 1 := by
  intro port D
  obtain ⟨hforge, hideal⟩ := eval_forgeAuthGMW3_separates C hi S κ z
  exact ⟨⟨isPPT_queryOpenEnv 3 i, .inr ⟨1, fun k bs => by
      simpa only [Polynomial.eval_one] using isQueryBounded_queryOpenEnv 3 i C k bs⟩⟩,
    by
      rw [advantage, hforge, hideal]
      simp [Game.advantage, Game.succProbability]⟩

-- Instantiate the separation witness on both corrupted-majority shapes `{0, 1}` and `{1, 2}`.
private example
    (S : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWBackQ 3) (AuthGMWBackR 3)
      (AuthGMWOfHCom2OTRealQ 3) (AuthGMWOfHCom2OTRealR 3)) (κ : ℕ) (z : List Bool) :=
  And.intro (advantage_forgeAuthGMW3_eq_one {0, 1} (i := 2) (by decide) S κ z)
    (advantage_forgeAuthGMW3_eq_one {1, 2} (i := 0) (by decide) S κ z)

/-! ### External tests for `AuthGMWWordOfBitOT` and `MultiSessionSim` -/

private theorem computable_linCap_unary : ComputableInPolyTime linCap encUnary encUnary := by
  unfold linCap
  realize_ppt

private theorem bitOT_certs_at (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    let port := authGMWOfBitOTRealNetPort n
    let D := dummyAdversary n (AuthGMWOfBitOTRealQ n) (AuthGMWOfBitOTRealR n)
    (authGMWWordProtocolOfBitOT n linCap).IsPPT
        (authGMWPartyPort n) (authGMWOfBitOTCompNetPort n) ∧
      SteadyAdversaryAdmissible (authGMWOfHCom2OTRealNetPort n) port
        (authGMWWordSlotSimOfBitOT n linCap) ∧
      SteadyAdversaryAdmissible (authGMWIdealNetPort n) port (authGMWWordSimOfBitOT n linCap) ∧
      (authGMWWordSimOfBitOT n linCap).IsPPT (authGMWIdealNetPort n) port ∧
      (compSim (authGMWWordSimOfBitOT n linCap) D).IsPPT (authGMWIdealNetPort n) port ∧
      Computational.ConcreteEmulates
        (authGMWOfBitOTCallSource n control) (authGMWWordCallTarget n control)
        (authGMWWordProtocolOfBitOT n linCap) (fAuthGMWWord n linCap).toProtocol
        (fun _ q => q) (authGMWOfBitOTErr n linCap) ∧
      Computational.EmulatesOn (authGMWPartyPort n) control
        (authGMWOfBitOTSource n control) (authGMWWordTarget n Q R)
        (authGMWWordProtocolOfBitOT n linCap) (fAuthGMWWord n linCap).toProtocol ∧
      Computational.EmulatesOn (authGMWPartyPort n) control
        (authGMWOfBitOTSource n control) (authGMWWordTarget n Q R)
        (authGMWWordProtocolOfBitOT n linCap) (fAuthGMW n linCap).toProtocol ∧
      Negligible (fun κ => authGMWOfBitOTErr n linCap κ (κ + 1)) :=
  ⟨authGMWWordProtocolOfBitOT_isPPT n computable_linCap_unary,
    steadyAdversaryAdmissible_authGMWWordSlotSimOfBitOT n computable_linCap_unary,
    steadyAdversaryAdmissible_authGMWWordSimOfBitOT n computable_linCap_unary,
    authGMWWordSimOfBitOT_isPPT n computable_linCap_unary,
    isPPT_compSim_authGMWWordSimOfBitOT n computable_linCap_unary
      (authGMWOfBitOTSource_eligible_dummy n).2,
    authGMWWordOfBitOT_concreteEmulates_of_syncBarrier n computable_linCap_unary control,
    authGMWWordOfBitOT_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier
      n computable_linCap_unary control,
    authGMWWordOfBitOT_emulatesOn_admissible_of_syncBarrier n computable_linCap_unary control,
    negligible_authGMWOfBitOTErr n polyBounded_linCap (by fun_prop)⟩

-- Certificates and emulation at `n = 1, 2, 3` over an arbitrary control port.
private example {Q R : Type} (control : WordPort Q R) :=
  And.intro (bitOT_certs_at 1 control)
    (And.intro (bitOT_certs_at 2 control) (bitOT_certs_at 3 control))

/-- Closed run of `dummyAdversary` and the one-call `queryOpenEnv n i` for an arbitrary corruption
set: admitted at `q = 1`, with the concrete bound at `κ = 100` and asymptotic closeness. -/
private theorem bitOT_closed_check (n : ℕ) [NeZero n] (i : Fin n) (C : Finset (Fin n)) :
    let port := authGMWOfBitOTRealNetPort n
    let D := dummyAdversary n (AuthGMWOfBitOTRealQ n) (AuthGMWOfBitOTRealR n)
    let Z := queryOpenEnv n i
    (authGMWOfBitOTCallSource n port).tester 100 1 D C Z unaryDraw ∧
      Game.advantage
        (Computational.sampled (exec (authGMWWordProtocolOfBitOT n linCap) D C Z) unaryDraw 100)
        (Computational.sampled (exec (fAuthGMWWord n linCap).toProtocol
          (compSim (authGMWWordSimOfBitOT n linCap) D) C Z) unaryDraw 100) ≤
        authGMWOfBitOTErr n linCap 100 1 ∧
      Negligible (fun k => Game.advantage
        (Computational.sampled (exec (authGMWWordProtocolOfBitOT n linCap) D C Z) unaryDraw k)
        (Computational.sampled (exec (fAuthGMWWord n linCap).toProtocol
          (authGMWWordSimOfBitOT n linCap) C Z) unaryDraw k)) := by
  intro port D Z
  have hq1 : (authGMWOfBitOTCallSource n port).tester 100 1 D C Z unaryDraw :=
    .inr fun z _ => isQueryBounded_queryOpenEnv n i C 100 z
  exact ⟨hq1,
    (authGMWWordOfBitOT_concreteWitness_of_syncBarrier n computable_linCap_unary port
      (authGMWOfBitOTSource_eligible_dummy n)).bound 100 1 C Z unaryDraw hq1,
    (authGMWWordOfBitOTDummyWitness_of_syncBarrier n computable_linCap_unary).close C Z
      ⟨isPPT_queryOpenEnv n i, .inr ⟨1, fun κ z => by
        simpa only [Polynomial.eval_one] using isQueryBounded_queryOpenEnv n i C κ z⟩⟩
      unaryDraw isPPTOn_unaryDraw⟩

-- Closed runs polling an honest party at `n = 2` (`∅`, `{0}`, `{1}`) and `n = 3` (`{1}`, `{0, 1}`,
-- `{1, 2}`), and polling a corrupted party when everybody is corrupted.
private example :=
  And.intro (And.intro (bitOT_closed_check 2 0 ∅)
      (And.intro (bitOT_closed_check 2 1 {0}) (bitOT_closed_check 2 0 {1})))
    (And.intro (And.intro (bitOT_closed_check 3 0 {1})
        (And.intro (bitOT_closed_check 3 2 {0, 1}) (bitOT_closed_check 3 0 {1, 2})))
      (And.intro (bitOT_closed_check 2 0 {0, 1}) (bitOT_closed_check 3 0 Finset.univ)))

-- Nontrivial numeric error bounds `0 < err < 1` at `κ = 100`, `q = 1` for `n = 2` and `n = 3`.
private example :
    (0 < authGMWOfBitOTErr 2 linCap 100 1 ∧ authGMWOfBitOTErr 2 linCap 100 1 < 1) ∧
      0 < authGMWOfBitOTErr 3 linCap 100 1 ∧ authGMWOfBitOTErr 3 linCap 100 1 < 1 := by
  have hpc2 : pairCount 2 = 1 := by decide
  have hpc3 : pairCount 3 = 3 := by decide
  norm_num [authGMWOfBitOTErr, authGMWBitOTComErr, authGMWBitOTSlotSimBudget, authGMWOfHCom2OTErr,
    authGMWOfHCom2OTBaseErr, authGMWOfHCom2OTCalls, hpc2, hpc3, hComMulOfHCom2Err, hComMulOTErr,
    hComMulOTCalls, authGMWWordErr, authGMWPairCap, authGMWMultiCap, mpGMWPairStride,
    mpGMWMultiStride, authGMWHybridBudget, ucAbsorbBound, linCap, mulExtCap, mulSlotStride,
    mulCheckReps, mulOTLen]

-- Downward-closed corruption sets at `n = 3`: bounds for unbounded adversaries and environments,
-- and admission at `q = 0`. The set `{1}` is rejected at `q = 0`.
private example {Q R : Type}
    (A : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput
      (AuthGMWOfBitOTCompNetQ 3) (AuthGMWOfBitOTCompNetR 3) Q R)
    (Z : Environment 3 (AuthGMWInput 3) AuthGMWOutput Q R) (κ : ℕ) (z : List Bool) :
    (∀ C : Finset (Fin 3), C ∈ ([∅, {0}, {0, 1}, Finset.univ] : List (Finset (Fin 3))) →
      advantage (authGMWWordProtocolOfBitOT 3 linCap) (fAuthGMWWord 3 linCap).toProtocol A
          (compSim (authGMWWordSimOfBitOT 3 linCap) A) C Z κ z ≤ authGMWOfBitOTBaseErr 3 linCap κ ∧
        (authGMWOfBitOTCallSource 3 (authGMWOfBitOTRealNetPort 3)).tester κ 0
          (dummyAdversary 3 _ _) C (queryOpenEnv 3 2) unaryDraw) ∧
      ¬ (authGMWOfBitOTCallSource 3 (authGMWOfBitOTRealNetPort 3)).tester κ 0
        (dummyAdversary 3 _ _) {1} (queryOpenEnv 3 0) unaryDraw := by
  refine ⟨fun C hC => ?_, ?_⟩
  · have hdown : ∀ a b : Fin 3, a < b → b ∈ C → a ∈ C := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl | rfl <;> decide
    exact ⟨advantage_authGMWWordProtocolOfBitOT_compSim_le_of_exact 3 linCap A hdown Z κ z,
      .inl hdown⟩
  · rintro (hC | hq)
    · exact absurd (hC 0 1 (by decide) (by simp)) (by simp)
    · have h0 := hq (encUnary κ) (by simp [unaryDraw])
      rw [absorbAdversary_dummy] at h0
      exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp
        ((OracleComp.isCostBounded_map_iff _ _ _).mp h0)).1 (by decide)

-- Boundaries: zero error at `n = 0` and at `n = 1` with zero capacity, positive error at `n = 2`
-- with zero capacity, and `SteadyAdversaryAdmissible.multiHybridSim` for every `m`.
private example (κ q m : ℕ) :
    authGMWOfBitOTErr 0 linCap κ q = 0 ∧ authGMWOfBitOTErr 1 (fun _ => 0) κ q = 0 ∧
      0 < authGMWOfBitOTBaseErr 2 (fun _ => 0) 0 ∧
      SteadyAdversaryAdmissible
        ((authGMWPartyPort 1).sum
          (WordPort.multiNet m (authGMWNetPort 1) ((WordPort.party hcomMulIn).sum hcomMulBackPort)))
        ((authGMWPartyPort 1).sum
          (WordPort.multiNet m (authGMWNetPort 1) ((WordPort.party hcomMulIn).sum hcomMulBackPort)))
        (multiHybridSim (m := m) (n := 1) (In := AuthGMWInput 1) (Out := AuthGMWOutput)
          (NetQ := AuthGMWNetQ 1) (NetR := AuthGMWNetR)
          fun _ => dummyAdversary 1 (RoutedNetQ 1 HComMulInput HComMulBackdoor)
            (RoutedNetR HComMulOutput HComMulBackR)) := by
  have hpc0 : pairCount 0 = 0 := by decide
  have hpc1 : pairCount 1 = 0 := by decide
  have hpc2 : pairCount 2 = 1 := by decide
  exact ⟨by simp [authGMWOfBitOTErr, authGMWBitOTComErr, authGMWOfHCom2OTErr,
      authGMWOfHCom2OTBaseErr, authGMWWordErr, hpc0],
    by simp [authGMWOfBitOTErr, authGMWBitOTComErr, authGMWOfHCom2OTErr, authGMWOfHCom2OTBaseErr,
      authGMWMultiCap, authGMWWordErr, hpc1],
    by norm_num [authGMWOfBitOTBaseErr, authGMWBitOTComErr, hpc2],
    .multiHybridSim (authGMWPartyPort 1) (authGMWNetPort 1) fun _ =>
      steadyAdversaryAdmissible_dummy 1 _⟩

/-- Separation witness: the broken protocol `forgeAuthGMW3` does not emulate
`fAuthGMWWord 3 linCap` under any source profile that accepts `dummyAdversary` and
`queryOpenEnv 3 0` at `{1, 2}`, and any target profile. -/
private theorem not_emulatesOn_forgeAuthGMW3 {NQ NR : Type}
    {port : WordPort (RoutedNetQ 3 (AuthGMWInput 3) NQ)
      (RoutedNetR AuthGMWOutput (AuthGMWNetR ⊕ NR))}
    {source : Computational.Profile 3 (AuthGMWInput 3) AuthGMWOutput NQ (AuthGMWNetR ⊕ NR)
      (RoutedNetQ 3 (AuthGMWInput 3) NQ) (RoutedNetR AuthGMWOutput (AuthGMWNetR ⊕ NR))}
    {target : Computational.Profile 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWBackQ 3)
      (AuthGMWBackR 3) (RoutedNetQ 3 (AuthGMWInput 3) NQ)
      (RoutedNetR AuthGMWOutput (AuthGMWNetR ⊕ NR))}
    (hD : source.Eligible port (dummyAdversary 3 _ _))
    (hZ : source.Tests (authGMWPartyPort 3) port (dummyAdversary 3 _ _) {1, 2} (queryOpenEnv 3 0)) :
    ¬ Computational.EmulatesOn (authGMWPartyPort 3) port source target
      forgeAuthGMW3 (fAuthGMWWord 3 linCap).toProtocol := by
  intro h
  obtain ⟨S, w⟩ := h _ hD
  have hneg := w.close {1, 2} (queryOpenEnv 3 0) hZ unaryDraw isPPTOn_unaryDraw
  have hsep := eval_forgeAuthGMW3_separates {1, 2} (i := 0) (by decide) S
  refine not_negligible_const one_ne_zero (negligible_of_le hneg fun k => le_of_eq ?_)
  simp only [Computational.sampled, (hsep _ _).1, (hsep _ _).2, PMF.bind_const]
  simp [Game.advantage, Game.succProbability]

private theorem tests_queryOpenEnv :
    (authGMWOfBitOTSource 3 (authGMWOfBitOTRealNetPort 3)).Tests (authGMWPartyPort 3)
      (authGMWOfBitOTRealNetPort 3) (dummyAdversary 3 _ _) {1, 2} (queryOpenEnv 3 0) :=
  ⟨isPPT_queryOpenEnv 3 0, .inr ⟨1, fun k bs => by
    simpa only [Polynomial.eval_one] using isQueryBounded_queryOpenEnv 3 0 {1, 2} k bs⟩⟩

-- The emulation relation of `authGMWWordProtocolOfBitOT` is not vacuous.
private example :
    ¬ Computational.EmulatesOn (authGMWPartyPort 3) (authGMWOfBitOTRealNetPort 3)
      (authGMWOfBitOTSource 3 (authGMWOfBitOTRealNetPort 3)) (authGMWWordTarget 3 _ _)
      forgeAuthGMW3 (fAuthGMWWord 3 linCap).toProtocol :=
  not_emulatesOn_forgeAuthGMW3 (authGMWOfBitOTSource_eligible_dummy 3) tests_queryOpenEnv

/-! ### External tests for `AuthGMWWordOfBitOTExecCut` -/

private theorem computable_authGMWParty_query (n : ℕ) [NeZero n] {α : Type} {enc : α ↪ List Bool}
    {w : α → ℕ} {b : α → Bool} (hw : ComputableInPolyTime w enc encNat)
    (hb : ComputableInPolyTime b enc encBool) (i : Fin n) :
    ComputableInPolyTime (fun a => (authGMWPartyPort n).query (i, .commitInput (w a) i (b a)))
        enc encBits ∧
      ComputableInPolyTime (fun a => (authGMWPartyPort n).query (i, .queryWire (w a)))
        enc encBits := by
  have hc : ComputableInPolyTime (fun a => AuthGMWInput.commitInput (w a) i (b a)) enc
      (authGMWInputPort n).query :=
    ((ComputableInPolyTime.sumInl _ _).comp
      (hw.prod ((ComputableInPolyTime.const i).prod hb))).of_enc_eq fun _ =>
        authGMWInputPort_query_apply n _
  have hq : ComputableInPolyTime (fun a => (AuthGMWInput.queryWire (w a) : AuthGMWInput n)) enc
      (authGMWInputPort n).query :=
    ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
      ((ComputableInPolyTime.sumInr _ _).comp
        ((ComputableInPolyTime.sumInl _ _).comp hw)))).of_enc_eq fun _ =>
          authGMWInputPort_query_apply n _
  exact ⟨((ComputableInPolyTime.const i).prod hc).encoding_comp,
    ((ComputableInPolyTime.const i).prod hq).encoding_comp⟩

/-- Interactive environment that inputs its auxiliary bit through party `i` on wire `κ`, makes the
control calls `q κ` and `q'`, and polls wire `κ`. -/
private def wireEnv (n : ℕ) (i : Fin n) {Q R : Type} (q : ℕ → Q) (q' : Q) :
    Environment n (AuthGMWInput n) AuthGMWOutput Q R := fun κ z => do
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ Q R)
    (.inl (i, .commitInput κ i (z.headD false)))
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ Q R) (.inr (q κ))
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ Q R) (.inr q')
  let o ← ProbOracleComp.query (spec := execSpec n _ _ Q R) (.inl (i, .queryWire κ))
  pure (o.isSome || z.headD false)

private theorem wireEnv_isPPT (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type} {port : WordPort Q R}
    {q : ℕ → Q} (hq : ComputableInPolyTime (fun κ => port.query (q κ)) encUnary encBits) (q' : Q) :
    (wireEnv n i q q').IsPPT (authGMWPartyPort n) port := by
  let iE := WordInterface.exec (authGMWPartyPort n) port
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hs : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  obtain ⟨hc, hw⟩ := computable_authGMWParty_query n
    (ComputableInPolyTime.unary_to_binary.comp hs) hb i
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ()) hc hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ()) (hq.comp hs) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (port.query q')) hlim
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ()) hw hlim
  have _ := (authGMWPartyPort n).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((authGMWPartyPort n).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.seq (hq₄.bind_with
    (second := fun e u => pure (((authGMWPartyPort n).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn)))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [wireEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem hasPolyRequestCost_wireEnv (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    {port : WordPort Q R} {q : ℕ → Q}
    (hq : ComputableInPolyTime (fun κ => port.query (q κ)) encUnary encBits) (q' : Q) :
    HasPolyRequestCost (authGMWPartyPort n) port (wireEnv n i q q') := by
  have hs : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) (encProd encUnary encBits)
      encUnary := .fst encUnary encBits
  obtain ⟨hc, hw⟩ := computable_authGMWParty_query n
    (ComputableInPolyTime.unary_to_binary.comp hs)
    (b := fun p : ℕ × List Bool => p.2.headD false) (by realize_ppt) i
  have hq₁ := hq.comp hs
  simp only [Function.comp_def] at hc hw hq₁
  exact ⟨fun p =>
      ((authGMWPartyPort n).query (i, .commitInput p.1 i (p.2.headD false))).length + 1 +
      (((port.query (q p.1)).length + 1) + (((port.query q').length + 1) +
      ((((authGMWPartyPort n).query (i, .queryWire p.1)).length + 1) + 0))),
    by realize_ppt, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Execution-capped emulation at an arbitrary corruption set `C`: `dummyAdversary` and an
interactive `wireEnv`, whose control calls input a bit for party `0` through the adversary and
activate the network of party `i`, are admitted by the source; the dummy and composed simulators
satisfy the execution-capped target; the real execution is capped; both output laws are strict PPT;
and the sampled advantages for the growing sampler `1 ^ κ` are negligible. -/
private theorem bitOT_execCut_check (n : ℕ) [NeZero n] (i : Fin n) (C : Finset (Fin n)) :
    let port := authGMWOfBitOTRealNetPort n
    let D := dummyAdversary n (AuthGMWOfBitOTRealQ n) (AuthGMWOfBitOTRealR n)
    let Z := wireEnv n i (Q := AuthGMWOfBitOTRealQ n) (R := AuthGMWOfBitOTRealR n)
      (fun κ => .inl (0, .commitInput κ 0 true)) (.inr (.outer (.initZero i)))
    let S := authGMWWordSimOfBitOT n linCap
    let π := authGMWWordProtocolOfBitOT n linCap
    let φ := (fAuthGMWWord n linCap).toProtocol
    (authGMWWordOfBitOTExecCutSource n port).Tests (authGMWPartyPort n) port D C Z ∧
      (authGMWExecCutTarget n linCap port).Tests (authGMWPartyPort n) port S C Z ∧
      (authGMWExecCutTarget n linCap port).Tests (authGMWPartyPort n) port (compSim S D) C Z ∧
      Computational.ExecCap (authGMWPartyPort n) (authGMWOfBitOTCompNetPort n) port π D C Z ∧
      IsPPT encBool (fun κ z => exec φ (compSim S D) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec π D C Z κ z) ∧
      Negligible (fun κ => Game.advantage (Computational.sampled (exec π D C Z) unaryDraw κ)
        (Computational.sampled (exec φ S C Z) unaryDraw κ)) ∧
      Negligible (fun κ => Game.advantage (Computational.sampled (exec π D C Z) unaryDraw κ)
        (Computational.sampled (exec φ (compSim S D) C Z) unaryDraw κ)) := by
  intro port D Z S π φ
  have hq : ComputableInPolyTime (fun κ => port.query (.inl (0, .commitInput κ 0 true)))
      encUnary encBits :=
    ComputableInPolyTime.bitsCons (.const false) (computable_authGMWParty_query n
      ComputableInPolyTime.unary_to_binary (.const true) 0).1
  have hD : (authGMWWordOfBitOTExecCutSource n port).Eligible port D :=
    authGMWOfBitOTSource_eligible_dummy n
  have hcalls : (absorbAdversary C D Z).PolyBounded 4 := fun κ z => by
    rw [absorbAdversary_dummy, Polynomial.eval_ofNat]
    exact (OracleComp.IsCostBounded.query _).bind (m := 3) fun _ =>
      (OracleComp.IsCostBounded.query _).bind (m := 2) fun _ =>
        (OracleComp.IsCostBounded.query _).bind (m := 1) fun _ =>
          (OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0
  have hcost := hasPolyRequestCost_wireEnv n i hq (.inr (.outer (.initZero i)))
  have hZ : (authGMWWordOfBitOTExecCutSource n port).Tests (authGMWPartyPort n) port D C Z :=
    ⟨wireEnv_isPPT n i hq _, .inr ⟨4, hcalls⟩, hcost⟩
  have hdummy := authGMWWordOfBitOT_execCut_dummy_witness_of_syncBarrier n computable_linCap_unary
  have hadm := authGMWWordOfBitOT_execCut_admissible_witness_of_syncBarrier n
    computable_linCap_unary port hD
  exact ⟨hZ, hdummy.carry C Z hZ, hadm.carry C Z hZ,
    execCap_authGMWWordProtocolOfBitOT_of_cost n computable_linCap_unary hD.1
      hD.2.requestCostBounded C Z hcost,
    isPPT_ideal_exec_authGMWWordOfBitOT_of_cost n computable_linCap_unary hD.1
      hD.2.requestCostBounded C hZ.1 hcost,
    isPPT_real_exec_authGMWWordOfBitOT_of_cost n computable_linCap_unary hD.1
      hD.2.requestCostBounded C hZ.1 hcost,
    hdummy.close C Z hZ unaryDraw isPPTOn_unaryDraw, hadm.close C Z hZ unaryDraw isPPTOn_unaryDraw⟩

-- Honest pollers at `n = 1` (`∅`), `n = 2` (`{0}`, and `{1}`, which is not downward closed), and
-- `n = 3` (`{0, 1}`, and `{1}`, `{1, 2}`, `{0, 2}`, which are not), and full corruption at `n = 3`.
private example :=
  And.intro (And.intro (bitOT_execCut_check 1 0 ∅)
      (And.intro (bitOT_execCut_check 2 1 {0}) (bitOT_execCut_check 2 0 {1})))
    (And.intro (And.intro (bitOT_execCut_check 3 2 {0, 1}) (bitOT_execCut_check 3 2 {1}))
      (And.intro (And.intro (bitOT_execCut_check 3 0 {1, 2}) (bitOT_execCut_check 3 1 {0, 2}))
        (bitOT_execCut_check 3 0 Finset.univ)))

private example : (¬ ∀ i j : Fin 2, i < j → j ∈ ({1} : Finset _) → i ∈ ({1} : Finset _)) ∧
    ∀ C ∈ ({{1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 3))), ¬ ∀ i j, i < j → j ∈ C → i ∈ C := by
  decide

-- Emulation into the execution-capped target at `n = 1, 2, 3` over an arbitrary control port.
private example {Q R : Type} (control : WordPort Q R) :=
  And.intro
    (authGMWWordOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier 1 computable_linCap_unary
      control)
    (And.intro
      (authGMWWordOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier 2 computable_linCap_unary
        control)
      (authGMWWordOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier 3 computable_linCap_unary
        control))

/-- The broken protocol `forgeAuthGMW3` does not emulate `fAuthGMWWord 3 linCap` under the
execution-capped source and target, so that emulation relation is not vacuous either. -/
private example :
    ¬ Computational.EmulatesOn (authGMWPartyPort 3) (authGMWOfBitOTRealNetPort 3)
      (authGMWWordOfBitOTExecCutSource 3 (authGMWOfBitOTRealNetPort 3))
      (authGMWExecCutTarget 3 linCap (authGMWOfBitOTRealNetPort 3))
      forgeAuthGMW3 (fAuthGMWWord 3 linCap).toProtocol :=
  not_emulatesOn_forgeAuthGMW3 (authGMWOfBitOTSource_eligible_dummy 3)
    ⟨tests_queryOpenEnv.1, tests_queryOpenEnv.2, _, .const _, fun _ _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩

private def bitsPort : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

/-! #### A non-steady adversary -/

/-- Call to the corrupt party `0` of session `0`, whose replies carry an unbounded slot index. -/
private def slotQuery : AuthGMWOfBitOTRealQ 3 :=
  .inr (.sub 0 (.inl ((0 : Fin 3), .queryCommit 0 0)))

/-- Adversary that answers every control word by the reply to its previous fixed query `q0`, which
it stores verbatim, so that its state grows with the replies it receives. -/
private noncomputable def storeReplyAdv {NQ NR : Type} (net : WordPort NQ NR) (q0 : NQ) :
    Adversary 3 (List Bool) (List Bool) NQ NR := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => do
      let r ← ProbOracleComp.query (spec := netSpec NQ NR) q0
      return (s, net.reply r) }

private theorem storeReplyAdv_isPPT {NQ NR : Type} (net : WordPort NQ NR) (q0 : NQ) :
    (storeReplyAdv net q0).IsPPT net bitsPort := by
  let iN := WordInterface.net net
  let EArg := encHandlerCall (encPPTParam 3) (encFinite (WordInterface.net bitsPort).Channel)
    encBits
  obtain ⟨bound, hbound_poly, hbound_le⟩ := iN.exists_polyBounded_reply_take (n := 3)
  obtain ⟨c, d, hcd⟩ := hbound_poly.exists_le
  have hq : IsOraclePPTOn (Operation := iN.Channel) EArg encBits fun x =>
      iN.reply q0 <$> ProbOracleComp.lowerWith iN x.1.replyBound
        (ProbOracleComp.query (spec := netSpec _ _) q0) :=
    iN.isOraclePPTOn_lowerWith_query (.const (iN.channel q0))
      (.const (iN.request q0)) (by
        unfold EArg encHandlerCall
        fun_prop)
  have hmap := hq.map_with (output := encProd encBits encBits) (f := fun x w => (x.2.2, w))
    (by realize_ppt)
  have hfst := (ComputableInPolyTime.fst (encPPTParam 3) encBits).polyBounded_length
  refine ⟨{ codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
            init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => by
                dsimp only [storeReplyAdv]
                simp [map_pure]
                rfl
            handle := hmap.of_eq fun x => by
              dsimp only [wordHandle, storeReplyAdv, StateT.run, iN]
              rw [ProbOracleComp.lowerWith_bind]
              simp only [Functor.map_map, ProbOracleComp.lowerWith_pure]
              rfl
            normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
            growth := fun p _ => bound p
            growth_poly := ((PolyBounded.const c).mul ((hfst.add (.const 1)).pow d)).mono
              fun x => hcd x.1
            preserve := fun p req s y hy => ?_ }⟩
  rw [wordHandle] at hy
  dsimp only [storeReplyAdv, StateT.run] at hy
  rw [ProbOracleComp.lowerWith_bind] at hy
  simp only [ProbOracleComp.lowerWith_pure] at hy
  obtain ⟨z, hz, hyz⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  obtain ⟨r, hr, hzr⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
  rw [OracleComp.eq_of_mem_supportWith_pure hzr] at hyz
  obtain ⟨rfl, rfl⟩ := hyz.symm
  obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q0 hr
  have hb := hbound_le p q0 u
  rw [List.take_of_length_le hu] at hb
  exact hb.trans (Nat.le_add_left _ _)

private theorem storeReplyAdv_requestCostBounded {NQ NR : Type} (net : WordPort NQ NR) (q0 : NQ) :
    AdversaryRequestCostBounded net bitsPort (storeReplyAdv net q0) :=
  ⟨fun _ _ => (net.query q0).length + 1 + 0, .const _,
    fun _ _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

private theorem not_steady_storeReplyAdv {NQ NR : Type} (net : WordPort NQ NR) (q0 : NQ)
    (r : ℕ → NR) (hr_inj : Function.Injective r) :
    ¬ SteadyAdversaryAdmissible net bitsPort (storeReplyAdv net q0) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let st : ℕ → List Bool := fun k => (cert.codec 0 ∅).enc (net.reply (r k))
  let s₀ : (storeReplyAdv net q0 0 ∅).State := ([] : List Bool)
  let req : (WordInterface.net bitsPort).Channel × List Bool := ((), [])
  let L := ((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ []
  have hle (k : ℕ) : (st k).length ≤ L := by
    have hmem : (encBits [], st k) ∈ OracleComp.support
        (wordHandle (storeReplyAdv net q0) (WordInterface.net net) (WordInterface.net bitsPort)
          cert.codec ⟨0, (net.reply (r k)).length, ∅⟩ req ((cert.codec 0 ∅).enc s₀)) := by
      rw [wordHandle, WordCodec.decode_enc]
      dsimp only [storeReplyAdv, StateT.run, s₀]
      rw [ProbOracleComp.lowerWith_bind]
      refine OracleComp.mem_supportWith_map_iff.mpr ⟨([], net.reply (r k)),
        OracleComp.mem_supportWith_bind_iff.mpr ⟨r k,
          (WordInterface.net net).mem_support_lowerWith_query q0 (r k) _ le_rfl, ?_⟩, rfl⟩
      rw [ProbOracleComp.lowerWith_pure]
      exact Set.mem_singleton_self _
    exact (cert.preserve _ req s₀ _ hmem).trans
      (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ _ []) _)
  exact Set.infinite_range_of_injective (f := st)
    (fun _ _ h => hr_inj (net.reply.injective ((cert.codec 0 ∅).enc.injective h)))
    ((List.finite_length_le Bool L).subset (Set.range_subset_iff.mpr hle))

private theorem committedSlotReply_injective {SubR : Fin (pairCount 3 + 1) → Type} :
    Function.Injective (fun k : ℕ =>
      (Sum.inr (Sum.inr ⟨(0 : Fin (pairCount 3 + 1)),
        Sum.inl (some (MultiHComOutput.committed (0 : Fin 3) k))⟩) :
        RoutedNetR AuthGMWOutput
          (AuthGMWNetR ⊕ Σ j, RoutedNetR (AuthGMWSubOut 3 j) (SubR j)))) := fun _ _ hr =>
  (MultiHComOutput.committed.inj (Option.some.inj (Sum.inl.inj
    (eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj hr))).2)))).2

-- The real-side cap and both output laws accept a strict-PPT adversary that is not steady, for
-- every corruption set and without a bound on the number of calls.
private example (C : Finset (Fin 3)) :
    let A := storeReplyAdv (authGMWOfBitOTRealNetPort 3) slotQuery
    let Z := wireEnv 3 2 (R := List Bool) (fun κ => List.replicate κ true) [true]
    ¬ SteadyAdversaryAdmissible (authGMWOfBitOTRealNetPort 3) bitsPort A ∧
      Computational.ExecCap (authGMWPartyPort 3) (authGMWOfBitOTCompNetPort 3) bitsPort
        (authGMWWordProtocolOfBitOT 3 linCap) A C Z ∧
      IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfBitOT 3 linCap) A C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord 3 linCap).toProtocol
        (compSim (authGMWWordSimOfBitOT 3 linCap) A) C Z κ z) := by
  have hq : ComputableInPolyTime (fun κ : ℕ => bitsPort.query (List.replicate κ true))
      encUnary encBits :=
    (show ComputableInPolyTime (fun κ : ℕ => κ) encUnary encUnary by fun_prop).encoding_comp
  have hZ := wireEnv_isPPT 3 2 hq [true]
  have hcost := hasPolyRequestCost_wireEnv 3 2 hq [true]
  have hA := storeReplyAdv_isPPT (authGMWOfBitOTRealNetPort 3) slotQuery
  have hcostA := storeReplyAdv_requestCostBounded (authGMWOfBitOTRealNetPort 3) slotQuery
  exact ⟨not_steady_storeReplyAdv _ slotQuery _ committedSlotReply_injective,
    execCap_authGMWWordProtocolOfBitOT_of_cost 3 computable_linCap_unary hA hcostA C _ hcost,
    isPPT_real_exec_authGMWWordOfBitOT_of_cost 3 computable_linCap_unary hA hcostA C hZ hcost,
    isPPT_ideal_exec_authGMWWordOfBitOT_of_cost 3 computable_linCap_unary hA hcostA C hZ hcost⟩

/-! #### Separation from the uncapped profiles -/

/-- Stateless adversary that never uses the network and answers a control word `w` by `w ++ w`. -/
private def doublingAdv {NQ NR : Type} : Adversary 3 (List Bool) (List Bool) NQ NR := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

private theorem doublingAdv_isPPT {NQ NR : Type} {net : WordPort NQ NR} :
    (doublingAdv (NQ := NQ) (NR := NR)).IsPPT net bitsPort := by
  let EArg := encHandlerCall (encPPTParam 3) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam 3 × (Unit × List Bool) × List Bool => x.2.1.2) EArg encBits := by
    unfold EArg encHandlerCall
    fun_prop
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (((hreq.bitsAppend hreq).prod
      (ComputableInPolyTime.const ([] : List Bool))).isOraclePPTOn).congr
        fun x _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private theorem doublingAdv_steady {NQ NR : Type} {net : WordPort NQ NR} :
    SteadyAdversaryAdmissible net bitsPort (doublingAdv (NQ := NQ) (NR := NR)) where
  steady := by
    obtain ⟨a⟩ := doublingAdv_isPPT (net := net)
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- `k` rounds that feed each control reply back as the next control request. -/
private def feedback (k : ℕ) (w : List Bool) :
    ProbOracleComp (execSpec 3 (AuthGMWInput 3) AuthGMWOutput (List Bool) (List Bool)) Bool :=
  OracleComp.iterate k (fun u => ProbOracleComp.query
    (spec := execSpec 3 (AuthGMWInput 3) AuthGMWOutput (List Bool) (List Bool)) (.inr u)) w >>=
      fun _ => pure true

/-- Environment running `κ + 1` rounds of `feedback` from a one-bit word. -/
private def feedbackEnv : Environment 3 (AuthGMWInput 3) AuthGMWOutput (List Bool) (List Bool) :=
  fun κ _ => feedback (κ + 1) [true]

private theorem feedbackEnv_isPPT : feedbackEnv.IsPPT (authGMWPartyPort 3) bitsPort := by
  let iE := WordInterface.exec (authGMWPartyPort 3) bitsPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool =>
      List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth (count := fun e => e.secParam + 1)
    (by fun_prop) (ComputableInPolyTime.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun e _ next hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [feedbackEnv, feedback, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem absorbAdversary_feedbackEnv {NQ NR : Type} (C : Finset (Fin 3)) (κ : ℕ)
    (z : List Bool) :
    absorbAdversary C (doublingAdv (NQ := NQ) (NR := NR)) feedbackEnv κ z = pure true := by
  let M := liftAdversary (n := 3) (In := AuthGMWInput 3) (Out := AuthGMWOutput)
    (doublingAdv (NQ := NQ) (NR := NR) κ C)
  let s₀ : M.State := PUnit.unit
  have hrun (k : ℕ) (w : List Bool) : M.runFrom (feedback k w) s₀ = pure (true, s₀) := by
    induction k generalizing w with
    | zero => rfl
    | succ k ih =>
      have hstep : (M.handle (.inr w)).run s₀ = pure (w ++ w, s₀) := by
        simp only [M, liftAdversary, Machine.liftRight, doublingAdv, StateT.run,
          Machine.liftRightProgram_pure, s₀]
      rw [feedback, OracleComp.iterate_succ_bind, bind_assoc, Machine.runFrom_bind,
        Machine.runFrom_query, hstep, pure_bind]
      exact ih (w ++ w)
  rw [absorbAdversary, Machine.link]
  change Prod.fst <$> M.runFrom (feedback (κ + 1) [true]) s₀ = _
  rw [hrun, map_pure]

/-- `k` feedback rounds against a machine that doubles every control word need a reply cap of at
least `2 ^ k` times the length of the initial word. -/
private theorem two_pow_mul_le_of_repliesFitOn {ιI : Type} {I : ιI → Type} {iI : WordInterface I}
    {M : Machine I (execSpec 3 (AuthGMWInput 3) AuthGMWOutput (List Bool) (List Bool))}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L k : ℕ} (hk : 0 < k)
    (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec (authGMWPartyPort 3) bitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool))) (feedback k w) s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [feedback, OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := execSpec 3 (AuthGMWInput 3) AuthGMWOutput
      (List Bool) (List Bool)) (.inr w) >>= _) = prog at hfit
    cases hfit with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      obtain ⟨s', hs'⟩ := hM w s
      have hmem : ((w ++ w, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hs']
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hlen : (w ++ w).length ≤ L := fits _ hmem
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa [two_mul] using hlen
      · have h := ih hk (w ++ w) s' (next _ hmem)
        rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
        exact h

/-- No simulator that answers every control word `w` by `w ++ w` satisfies
`Computational.AdversaryCap` with `feedbackEnv`. -/
private theorem not_adversaryCap_feedbackEnv {NQ NR : Type} {net : WordPort NQ NR}
    {S : Adversary 3 (List Bool) (List Bool) NQ NR} (C : Finset (Fin 3))
    (hS : ∀ κ w s, ∃ s', ((S κ C).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap (authGMWPartyPort 3) net bitsPort S C feedbackEnv := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s₀, hs₀⟩ := (S κ C).init.eval.support_nonempty
  have h := two_pow_mul_le_of_repliesFitOn (M := liftAdversary (S κ C)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    κ.succ_pos [true] s₀ (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

/-- Separation (#10521) at `n = 3` for every corruption set: `doublingAdv` is eligible, the uncapped
emulation theorem supplies the simulator `compSim (authGMWWordSimOfBitOT 3 linCap) doublingAdv`, and
both uncapped profiles admit `feedbackEnv`, even with call bound `0`. That simulator violates
`Computational.AdversaryCap` with `feedbackEnv`, so the execution-capped target rejects it, and
`authGMWWordOfBitOTExecCutSource` must reject `feedbackEnv`. -/
private example (C : Finset (Fin 3)) :
    let S := compSim (authGMWWordSimOfBitOT 3 linCap) doublingAdv
    (authGMWWordOfBitOTExecCutSource 3 bitsPort).Eligible bitsPort doublingAdv ∧
      (authGMWOfBitOTSource 3 bitsPort).Tests (authGMWPartyPort 3) bitsPort doublingAdv C
        feedbackEnv ∧
      Computational.Witness (authGMWPartyPort 3) bitsPort (authGMWOfBitOTSource 3 bitsPort)
        (authGMWWordTarget 3 (List Bool) (List Bool)) (authGMWWordProtocolOfBitOT 3 linCap)
        (fAuthGMWWord 3 linCap).toProtocol doublingAdv S ∧
      (authGMWWordTarget 3 (List Bool) (List Bool)).Tests (authGMWPartyPort 3) bitsPort S C
        feedbackEnv ∧
      ¬ Computational.AdversaryCap (authGMWPartyPort 3) (authGMWIdealNetPort 3) bitsPort S C
        feedbackEnv ∧
      ¬ (authGMWExecCutTarget 3 linCap bitsPort).Tests (authGMWPartyPort 3) bitsPort S C
        feedbackEnv ∧
      ¬ (authGMWWordOfBitOTExecCutSource 3 bitsPort).Tests (authGMWPartyPort 3) bitsPort
        doublingAdv C feedbackEnv := by
  intro S
  have hA : (authGMWWordOfBitOTExecCutSource 3 bitsPort).Eligible bitsPort doublingAdv :=
    ⟨doublingAdv_isPPT, doublingAdv_steady⟩
  have hcap : ¬ Computational.AdversaryCap (authGMWPartyPort 3) (authGMWIdealNetPort 3) bitsPort S
      C feedbackEnv :=
    not_adversaryCap_feedbackEnv C fun κ w s => ⟨s, by
      simp only [S, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
      rfl⟩
  have hrej : ¬ (authGMWExecCutTarget 3 linCap bitsPort).Tests (authGMWPartyPort 3) bitsPort S C
      feedbackEnv := fun h =>
    hcap ((tests_authGMWExecCutTarget_iff 3 linCap bitsPort S C feedbackEnv).mp h).2
  exact ⟨hA, ⟨feedbackEnv_isPPT, .inr ⟨0, fun κ z => by
      rw [absorbAdversary_feedbackEnv]
      exact OracleComp.IsCostBounded.pure _ _⟩⟩,
    authGMWWordOfBitOTWitness_of_syncBarrier 3 computable_linCap_unary bitsPort hA,
    ⟨feedbackEnv_isPPT, trivial⟩, hcap, hrej,
    fun h => hrej ((authGMWWordOfBitOT_execCut_admissible_witness_of_syncBarrier 3
      computable_linCap_unary bitsPort hA).carry C feedbackEnv h)⟩

/-! #### Request cost does not bound the number of calls -/

/-- Draw `k` private bits and make no call. -/
private def coins {Q R : Type} : ℕ →
    ProbOracleComp (execSpec 3 (AuthGMWInput 3) AuthGMWOutput Q R) Bool
  | 0 => pure true
  | k + 1 => ProbOracleComp.sample (ProbComp.unifFin 1) >>= fun _ => coins k

private theorem coins_cost_zero {Q R : Type} (port : WordPort Q R) :
    ∀ k, OracleComp.IsCostBounded
      (WordInterface.exec (authGMWPartyPort 3) port).requestCost (coins (Q := Q) (R := R) k) 0
  | 0 => OracleComp.IsCostBounded.pure true 0
  | k + 1 => (ProbOracleComp.isCostBounded_sample _ _).bind (m := 0) fun _ => coins_cost_zero port k

private theorem le_of_isQueryBounded_coins {Q R : Type} {k q : ℕ}
    (h : OracleComp.IsQueryBounded (coins (Q := Q) (R := R) k) q) : k ≤ q := by
  induction k generalizing q with
  | zero => exact Nat.zero_le q
  | succ k ih =>
    obtain ⟨hq, h⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    have := ih (h 0)
    omega

private theorem not_polyBounded_coins {Q R : Type} (C : Finset (Fin 3)) :
    ¬ ∃ p, (absorbAdversary C (dummyAdversary 3 Q R) (fun κ _ => coins (2 ^ κ))).PolyBounded p := by
  rintro ⟨p, hp⟩
  rw [absorbAdversary_dummy] at hp
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval p)
  obtain ⟨κ, hκ⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have h₁ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκ κ le_rfl
  exact absurd ((le_of_isQueryBounded_coins (hp κ [])).trans (hcd κ)) h₁.not_ge

private theorem runWith_lowerWith_coins {Q R State : Type} (port : WordPort Q R) (b : ℕ)
    (o : (WordInterface.exec (authGMWPartyPort 3) port).Channel × List Bool →
      StateT State PMF (List Bool)) (t : State) :
    ∀ k, ProbOracleComp.runWith o
        (ProbOracleComp.lowerWith (WordInterface.exec (authGMWPartyPort 3) port) b (coins k)) t =
      PMF.pure (true, t)
  | 0 => by simp only [coins, ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
  | k + 1 => by
    simp only [coins, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, Function.comp_def,
      runWith_lowerWith_coins port b o t k, PMF.bind_const]

-- Drawing `2 ^ κ` private bits has request cost `0` but no polynomial call bound, so
-- `HasPolyRequestCost` does not imply the call bound of `authGMWOfBitOTSource`. (Because the
-- discarded coins leave the lowered interaction law equal to `pure true`, it still satisfies
-- extensional `Environment.IsPPT`, as used in the `AuthGMWWordOfHCom2OTExecCut` check below.)
private example :
    let Z : Environment 3 (AuthGMWInput 3) AuthGMWOutput
      (AuthGMWOfBitOTRealQ 3) (AuthGMWOfBitOTRealR 3) := fun κ _ => coins (2 ^ κ)
    HasPolyRequestCost (authGMWPartyPort 3) (authGMWOfBitOTRealNetPort 3) Z ∧
      ¬ ∃ p, (absorbAdversary {1} (dummyAdversary 3 _ _) Z).PolyBounded p :=
  ⟨⟨fun _ => 0, .const 0, fun κ _ => coins_cost_zero _ (2 ^ κ)⟩, not_polyBounded_coins {1}⟩

/-! ### External tests for `AuthGMWWordOfHCom2OTExecCut` -/

/-- Execution-capped emulation for `authGMWWordProtocolOfHCom2OT` at an arbitrary corruption set `C`
using `dummyAdversary`, the `(κ, z)`-reading interactive `wireEnv`, and the scaling sampler
`unaryDraw` (`1 ^ κ`). -/
private theorem hcom2OT_execCut_check (n : ℕ) [NeZero n] (honest corrupt : Fin n)
    (C : Finset (Fin n)) :
    let port := authGMWOfHCom2OTRealNetPort n
    let D := dummyAdversary n (AuthGMWOfHCom2OTRealQ n) (AuthGMWOfHCom2OTRealR n)
    let Z := wireEnv n honest (Q := AuthGMWOfHCom2OTRealQ n) (R := AuthGMWOfHCom2OTRealR n)
      (fun κ => .inl (corrupt, .commitInput κ corrupt true)) (.inr (.outer (.initZero honest)))
    let S := authGMWWordSimOfHCom2OT n linCap
    let π := authGMWWordProtocolOfHCom2OT n linCap
    let φ := (fAuthGMWWord n linCap).toProtocol
    (authGMWWordOfHCom2OTExecCutSource n port).Eligible port D ∧
      (authGMWWordOfHCom2OTExecCutSource n port).Tests (authGMWPartyPort n) port D C Z ∧
      Computational.ExecCap (authGMWPartyPort n) (authGMWOfHCom2OTCompNetPort n) port π D C Z ∧
      (authGMWExecCutTarget n linCap port).Tests (authGMWPartyPort n) port S C Z ∧
      (authGMWExecCutTarget n linCap port).Tests (authGMWPartyPort n) port (compSim S D) C Z ∧
      IsPPT encBool (fun κ z => exec φ S C Z κ z) ∧
      IsPPT encBool (fun κ z => exec φ (compSim S D) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec π D C Z κ z) ∧
      Negligible (fun κ => Game.advantage (Computational.sampled (exec π D C Z) unaryDraw κ)
        (Computational.sampled (exec φ S C Z) unaryDraw κ)) ∧
      Negligible (fun κ => Game.advantage (Computational.sampled (exec π D C Z) unaryDraw κ)
        (Computational.sampled (exec φ (compSim S D) C Z) unaryDraw κ)) := by
  intro port D Z S π φ
  have hq : ComputableInPolyTime (fun κ => port.query (.inl (corrupt, .commitInput κ corrupt true)))
      encUnary encBits :=
    ComputableInPolyTime.bitsCons (.const false) (computable_authGMWParty_query n
      ComputableInPolyTime.unary_to_binary (.const true) corrupt).1
  have hD : (authGMWWordOfHCom2OTExecCutSource n port).Eligible port D :=
    authGMWOfHCom2OTSource_eligible_dummy n
  have hZppt := wireEnv_isPPT n honest hq (.inr (.outer (.initZero honest)))
  have hZcost := hasPolyRequestCost_wireEnv n honest hq (.inr (.outer (.initZero honest)))
  have hZ : (authGMWWordOfHCom2OTExecCutSource n port).Tests (authGMWPartyPort n) port D C Z :=
    ⟨hZppt, hZcost⟩
  have wD := authGMWWordOfHCom2OT_execCut_dummy_witness_of_syncBarrier n
    computable_linCap polyBounded_linCap
  have wA := authGMWWordOfHCom2OT_execCut_admissible_witness_of_syncBarrier n
    computable_linCap polyBounded_linCap port hD
  exact ⟨hD, hZ,
    execCap_authGMWWordProtocolOfHCom2OT_of_cost n computable_linCap hD.1
      hD.2.requestCostBounded C Z hZcost,
    wD.carry C Z hZ, wA.carry C Z hZ,
    wD.isPPT_ideal_exec rfl (fun h => h.2)
      (WordPort.computable_partyIndex (authGMWInputPort n))
      (fAuthGMWWord_isPPT n computable_linCap).toProtocol hZ,
    isPPT_ideal_exec_authGMWWordOfHCom2OT_execCut n computable_linCap hD.1
      hD.2.requestCostBounded C hZppt hZcost,
    isPPT_real_exec_authGMWWordOfHCom2OT_execCut n computable_linCap hD.1
      hD.2.requestCostBounded C hZppt hZcost,
    wD.close C Z hZ unaryDraw isPPTOn_unaryDraw, wA.close C Z hZ unaryDraw isPPTOn_unaryDraw⟩

-- `wireEnv` depends nontrivially on both `κ` and `z`, and `unaryDraw` grows in length with `κ`.
private example :
    let Z := wireEnv 3 0 (Q := AuthGMWOfHCom2OTRealQ 3) (R := AuthGMWOfHCom2OTRealR 3)
      (fun κ => .inl (1, .commitInput κ 1 true)) (.inr (.outer (.initZero 0)))
    Z 0 [] ≠ Z 1 [] ∧ Z 0 [] ≠ Z 0 [true] ∧ (∀ κ, (encUnary κ).length = κ) := by
  refine ⟨fun h => ?_, fun h => ?_, fun κ => by simp [encUnary_apply]⟩
  · cases h
  · cases h

-- Arbitrary-control-port `EmulatesOn` at `n = 1, 2, 3`, and `{2}` is also not downward closed.
private example {Q R : Type} (control : WordPort Q R) :=
  And.intro
    (authGMWWordOfHCom2OT_emulatesOn_execCut_admissible_of_syncBarrier 1
      computable_linCap polyBounded_linCap control)
    (And.intro
      (authGMWWordOfHCom2OT_emulatesOn_execCut_admissible_of_syncBarrier 2
        computable_linCap polyBounded_linCap control)
      (authGMWWordOfHCom2OT_emulatesOn_execCut_admissible_of_syncBarrier 3
        computable_linCap polyBounded_linCap control))

private example : ¬ ∀ a b : Fin 3, a < b → b ∈ ({2} : Finset (Fin 3)) → a ∈ ({2} : Finset _) := by
  decide

-- All static corruption sets at `n = 1, 2, 3` (downward-closed and non-downward-closed).
private example := And.intro (hcom2OT_execCut_check 1 0 0 ∅) (hcom2OT_execCut_check 1 0 0 {0})
private example :=
  And.intro (And.intro (hcom2OT_execCut_check 2 1 0 ∅) (hcom2OT_execCut_check 2 1 0 {0}))
    (And.intro (hcom2OT_execCut_check 2 0 1 {1}) (hcom2OT_execCut_check 2 0 1 {0, 1}))
private example :=
  And.intro
    (And.intro (And.intro (hcom2OT_execCut_check 3 2 0 ∅) (hcom2OT_execCut_check 3 2 0 {0}))
      (And.intro (hcom2OT_execCut_check 3 2 0 {0, 1}) (hcom2OT_execCut_check 3 0 1 {1})))
    (And.intro (And.intro (hcom2OT_execCut_check 3 0 2 {2}) (hcom2OT_execCut_check 3 1 2 {0, 2}))
      (And.intro (hcom2OT_execCut_check 3 0 1 {1, 2}) (hcom2OT_execCut_check 3 0 1 Finset.univ)))

-- Exponential `cap κ = 2 ^ κ` is accepted by the real, ideal, and composed-ideal `ExecCap` theorems
-- and both closed `IsPPT` laws (no `PolynomiallyBounded cap` hypothesis).
private example (C : Finset (Fin 3)) :
    let expCap : ℕ → ℕ := fun κ => 2 ^ κ
    let port := authGMWOfHCom2OTRealNetPort 3
    let D := dummyAdversary 3 (AuthGMWOfHCom2OTRealQ 3) (AuthGMWOfHCom2OTRealR 3)
    let Z := wireEnv 3 0 (Q := AuthGMWOfHCom2OTRealQ 3) (R := AuthGMWOfHCom2OTRealR 3)
      (fun κ => .inl (1, .commitInput κ 1 true)) (.inr (.outer (.initZero 0)))
    Computational.ExecCap (authGMWPartyPort 3) (authGMWOfHCom2OTCompNetPort 3) port
        (authGMWWordProtocolOfHCom2OT 3 expCap) D C Z ∧
      Computational.ExecCap (authGMWPartyPort 3) (authGMWBackPort 3) port
        (fAuthGMWWord 3 expCap).toProtocol (authGMWWordSimOfHCom2OT 3 expCap) C Z ∧
      Computational.ExecCap (authGMWPartyPort 3) (authGMWBackPort 3) port
        (fAuthGMWWord 3 expCap).toProtocol (compSim (authGMWWordSimOfHCom2OT 3 expCap) D) C Z ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord 3 expCap).toProtocol
        (compSim (authGMWWordSimOfHCom2OT 3 expCap) D) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfHCom2OT 3 expCap) D C Z κ z) := by
  have hcap := ComputableInPolyTime.binary_two_pow
  have hS := authGMWWordSimOfHCom2OT_isPPT 3 hcap
  have hD := authGMWOfHCom2OTSource_eligible_dummy 3
  have hq : ComputableInPolyTime
      (fun κ => (authGMWOfHCom2OTRealNetPort 3).query (.inl (1, .commitInput κ 1 true)))
      encUnary encBits :=
    ComputableInPolyTime.bitsCons (.const false) (computable_authGMWParty_query 3
      ComputableInPolyTime.unary_to_binary (.const true) 1).1
  have hZppt := wireEnv_isPPT 3 0 hq (.inr (.outer (.initZero 0)))
  have hZcost := hasPolyRequestCost_wireEnv 3 0 hq (.inr (.outer (.initZero 0)))
  exact ⟨execCap_authGMWWordProtocolOfHCom2OT_of_cost 3 hcap hD.1
      hD.2.requestCostBounded C _ hZcost,
    execCap_fAuthGMWWord_of_cost 3 _ hS C _ hZcost,
    execCap_fAuthGMWWord_compSim_of_cost 3 _ hS hD.1 hD.2.requestCostBounded C _ hZcost,
    isPPT_ideal_exec_authGMWWordOfHCom2OT_execCut 3 hcap hD.1 hD.2.requestCostBounded C hZppt
      hZcost,
    isPPT_real_exec_authGMWWordOfHCom2OT_execCut 3 hcap hD.1 hD.2.requestCostBounded C hZppt
      hZcost⟩

/-- At `n = 3` and non-downward-closed `C = {1, 2}`, `coins (2 ^ κ)` has `requestCost = 0` and
satisfies extensional `Environment.IsPPT` (its lowered law is `pure true`), so
`authGMWWordOfHCom2OTExecCutSource` accepts it while `authGMWOfHCom2OTSource` rejects it. -/
private example :
    let port := authGMWOfHCom2OTRealNetPort 3
    let D := dummyAdversary 3 (AuthGMWOfHCom2OTRealQ 3) (AuthGMWOfHCom2OTRealR 3)
    let Z : Environment 3 (AuthGMWInput 3) AuthGMWOutput
      (AuthGMWOfHCom2OTRealQ 3) (AuthGMWOfHCom2OTRealR 3) := fun κ _ => coins (2 ^ κ)
    (authGMWWordOfHCom2OTExecCutSource 3 port).Tests (authGMWPartyPort 3) port D {1, 2} Z ∧
      ¬ (authGMWOfHCom2OTSource 3 port).Tests (authGMWPartyPort 3) port D {1, 2} Z := by
  intro port D Z
  have hZppt : Z.IsPPT (authGMWPartyPort 3) port :=
    (ComputableInPolyTime.const true).isOraclePPTOn.congr fun e _ o t => by
      rw [ProbOracleComp.runWith_pure, runWith_lowerWith_coins]
  refine ⟨⟨hZppt, fun _ => 0, .const 0, fun κ _ => coins_cost_zero port (2 ^ κ)⟩, fun h => ?_⟩
  rcases h.2 with hdown | hpoly
  · exact absurd (hdown 0 1 (by decide) (by decide)) (by decide)
  · exact not_polyBounded_coins {1, 2} hpoly

/-- Refuted `Computational.EmulatesOn` witness for `authGMWWordOfHCom2OTExecCutSource` and
`authGMWExecCutTarget` using the shared `forgeAuthGMW3` and `queryOpenEnv 3 0` at `C = {1, 2}`. -/
private example :
    let port := authGMWOfHCom2OTRealNetPort 3
    ¬ Computational.EmulatesOn (authGMWPartyPort 3) port
      (authGMWWordOfHCom2OTExecCutSource 3 port) (authGMWExecCutTarget 3 linCap port)
      forgeAuthGMW3 (fAuthGMWWord 3 linCap).toProtocol :=
  not_emulatesOn_forgeAuthGMW3 (authGMWOfHCom2OTSource_eligible_dummy 3)
    ⟨isPPT_queryOpenEnv 3 0, _, .const _, fun _ _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩

/-- The non-steady `storeReplyAdv` fails `SteadyAdversaryAdmissible` and source eligibility, yet is
accepted by `execCap_authGMWWordProtocolOfHCom2OT_of_cost`, `execCap_fAuthGMWWord_compSim_of_cost`
(at both `linCap` and `2 ^ κ`), and both closed `IsPPT` laws for every `C : Finset (Fin 3)`. -/
private example (C : Finset (Fin 3)) :
    let q0 : AuthGMWOfHCom2OTRealQ 3 := .inr (.sub 0 (.inl ((0 : Fin 3), .queryCommit 0 0)))
    let A := storeReplyAdv (authGMWOfHCom2OTRealNetPort 3) q0
    let Z := wireEnv 3 2 (R := List Bool) (fun κ => List.replicate κ true) [true]
    ¬ SteadyAdversaryAdmissible (authGMWOfHCom2OTRealNetPort 3) bitsPort A ∧
      ¬ (authGMWWordOfHCom2OTExecCutSource 3 bitsPort).Eligible bitsPort A ∧
      Computational.ExecCap (authGMWPartyPort 3) (authGMWOfHCom2OTCompNetPort 3) bitsPort
        (authGMWWordProtocolOfHCom2OT 3 linCap) A C Z ∧
      Computational.ExecCap (authGMWPartyPort 3) (authGMWBackPort 3) bitsPort
        (fAuthGMWWord 3 linCap).toProtocol
        (compSim (authGMWWordSimOfHCom2OT 3 linCap) A) C Z ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord 3 linCap).toProtocol
        (compSim (authGMWWordSimOfHCom2OT 3 linCap) A) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfHCom2OT 3 linCap) A C Z κ z) ∧
      Computational.ExecCap (authGMWPartyPort 3) (authGMWOfHCom2OTCompNetPort 3) bitsPort
        (authGMWWordProtocolOfHCom2OT 3 fun κ => 2 ^ κ) A C Z ∧
      Computational.ExecCap (authGMWPartyPort 3) (authGMWBackPort 3) bitsPort
        (fAuthGMWWord 3 fun κ => 2 ^ κ).toProtocol
        (compSim (authGMWWordSimOfHCom2OT 3 fun κ => 2 ^ κ) A) C Z := by
  intro q0 A Z
  have hq : ComputableInPolyTime (fun κ : ℕ => bitsPort.query (List.replicate κ true))
      encUnary encBits :=
    (show ComputableInPolyTime (fun κ : ℕ => κ) encUnary encUnary by fun_prop).encoding_comp
  have hZ := wireEnv_isPPT 3 2 hq [true]
  have hcost := hasPolyRequestCost_wireEnv 3 2 hq [true]
  have hA := storeReplyAdv_isPPT (authGMWOfHCom2OTRealNetPort 3) q0
  have hcostA := storeReplyAdv_requestCostBounded (authGMWOfHCom2OTRealNetPort 3) q0
  have hnot := not_steady_storeReplyAdv (authGMWOfHCom2OTRealNetPort 3) q0 _
    committedSlotReply_injective
  have hexp := ComputableInPolyTime.binary_two_pow
  exact ⟨hnot, fun h => hnot h.2,
    execCap_authGMWWordProtocolOfHCom2OT_of_cost 3 computable_linCap hA hcostA C Z hcost,
    execCap_fAuthGMWWord_compSim_of_cost 3 linCap
      (authGMWWordSimOfHCom2OT_isPPT 3 computable_linCap) hA hcostA C Z hcost,
    isPPT_ideal_exec_authGMWWordOfHCom2OT_execCut 3 computable_linCap hA hcostA C hZ hcost,
    isPPT_real_exec_authGMWWordOfHCom2OT_execCut 3 computable_linCap hA hcostA C hZ hcost,
    execCap_authGMWWordProtocolOfHCom2OT_of_cost 3 hexp hA hcostA C Z hcost,
    execCap_fAuthGMWWord_compSim_of_cost 3 _ (authGMWWordSimOfHCom2OT_isPPT 3 hexp)
      hA hcostA C Z hcost⟩

/-- Separation (`#10521`) at `n = 3` for every `C : Finset (Fin 3)`: `doublingAdv` is eligible, both
uncapped profiles accept `feedbackEnv` (with an explicit uncapped `Computational.Witness` for
`compSim (authGMWWordSimOfHCom2OT 3 linCap) doublingAdv`), while both `doublingAdv` and the composed
simulator fail `Computational.AdversaryCap`, and both `authGMWExecCutTarget` and
`authGMWWordOfHCom2OTExecCutSource` reject `feedbackEnv`. -/
private example (C : Finset (Fin 3)) :
    let A : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ 3) (AuthGMWOfHCom2OTCompNetR 3) (List Bool) (List Bool) :=
      doublingAdv
    let S := compSim (authGMWWordSimOfHCom2OT 3 linCap) A
    (authGMWWordOfHCom2OTExecCutSource 3 bitsPort).Eligible bitsPort A ∧
      (authGMWOfHCom2OTSource 3 bitsPort).Tests (authGMWPartyPort 3) bitsPort A C feedbackEnv ∧
      Computational.Witness (authGMWPartyPort 3) bitsPort (authGMWOfHCom2OTSource 3 bitsPort)
        (authGMWWordTarget 3 (List Bool) (List Bool))
        (authGMWWordProtocolOfHCom2OT 3 linCap) (fAuthGMWWord 3 linCap).toProtocol A S ∧
      (authGMWWordTarget 3 (List Bool) (List Bool)).Tests (authGMWPartyPort 3) bitsPort S C
        feedbackEnv ∧
      ¬ Computational.AdversaryCap (authGMWPartyPort 3) (authGMWOfHCom2OTRealNetPort 3) bitsPort
        A C feedbackEnv ∧
      ¬ Computational.AdversaryCap (authGMWPartyPort 3) (authGMWIdealNetPort 3) bitsPort
        S C feedbackEnv ∧
      ¬ (authGMWExecCutTarget 3 linCap bitsPort).Tests (authGMWPartyPort 3) bitsPort S C
        feedbackEnv ∧
      ¬ (authGMWWordOfHCom2OTExecCutSource 3 bitsPort).Tests (authGMWPartyPort 3) bitsPort
        A C feedbackEnv := by
  intro A S
  have hA : (authGMWWordOfHCom2OTExecCutSource 3 bitsPort).Eligible bitsPort A :=
    ⟨doublingAdv_isPPT, doublingAdv_steady⟩
  have wc := authGMWWordOfHCom2OT_concreteWitness_of_syncBarrier 3 computable_linCap bitsPort hA
  have wUncap : Computational.Witness (authGMWPartyPort 3) bitsPort
      (authGMWOfHCom2OTSource 3 bitsPort) (authGMWWordTarget 3 (List Bool) (List Bool))
      (authGMWWordProtocolOfHCom2OT 3 linCap) (fAuthGMWWord 3 linCap).toProtocol A S := by
    refine ⟨wc.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun C' Z hZ draw _ => ?_⟩
    rcases hZ.2 with hC' | ⟨pZ, hpZ⟩
    · exact negligible_of_le (negligible_authGMWOfHCom2OTErr 3 polyBounded_linCap (.const 0))
        fun κ => wc.bound κ 0 C' Z draw (.inl hC')
    · exact negligible_of_le (negligible_authGMWOfHCom2OTErr 3 polyBounded_linCap (by fun_prop))
        fun κ => wc.bound κ (pZ.eval κ) C' Z draw (.inr fun z _ => hpZ κ z)
  have hnoA : ¬ Computational.AdversaryCap (authGMWPartyPort 3) (authGMWOfHCom2OTRealNetPort 3)
      bitsPort A C feedbackEnv :=
    not_adversaryCap_feedbackEnv C fun _ _ s => ⟨s, rfl⟩
  have hnoS : ¬ Computational.AdversaryCap (authGMWPartyPort 3) (authGMWIdealNetPort 3)
      bitsPort S C feedbackEnv :=
    not_adversaryCap_feedbackEnv C fun _ _ s => ⟨s, by
      simp only [S, A, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩
  have hrejT : ¬ (authGMWExecCutTarget 3 linCap bitsPort).Tests (authGMWPartyPort 3) bitsPort S C
      feedbackEnv :=
    fun h => hnoS ((tests_authGMWExecCutTarget_iff 3 linCap bitsPort S C feedbackEnv).mp h).2
  exact ⟨hA, ⟨feedbackEnv_isPPT, .inr ⟨0, fun κ z => by
      rw [absorbAdversary_feedbackEnv]
      exact OracleComp.IsCostBounded.pure _ _⟩⟩,
    wUncap, ⟨feedbackEnv_isPPT, trivial⟩, hnoA, hnoS, hrejT,
    fun h => hrejT ((authGMWWordOfHCom2OT_execCut_admissible_witness_of_syncBarrier 3
      computable_linCap polyBounded_linCap bitsPort hA).carry C feedbackEnv h)⟩

end CslibFrontierTests.Crypto.AuthGMWWordOfHCom2OTTests
