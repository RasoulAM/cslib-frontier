/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBitOT
import CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment
import CslibFrontier.Crypto.Protocols.UC.HybridFunctionality
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSessionSim
import CslibFrontier.Crypto.Protocols.UC.PPT.MultiSessionSim
import CslibFrontier.Crypto.Protocols.UC.PPT.PairEmbedSim
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.RealizePPT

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
`fAuthGMWWord 3 linCap` under the source profile of `authGMWWordProtocolOfBitOT`, so that emulation
relation is not vacuous. -/
private theorem not_emulatesOn_forgeAuthGMW3 :
    ¬ Computational.EmulatesOn (authGMWPartyPort 3) (authGMWOfBitOTRealNetPort 3)
      (authGMWOfBitOTSource 3 (authGMWOfBitOTRealNetPort 3)) (authGMWWordTarget 3 _ _)
      forgeAuthGMW3 (fAuthGMWWord 3 linCap).toProtocol := by
  intro h
  obtain ⟨S, w⟩ := h _ (authGMWOfBitOTSource_eligible_dummy 3)
  have hneg := w.close {1, 2} (queryOpenEnv 3 0) ⟨isPPT_queryOpenEnv 3 0, .inr ⟨1, fun k bs => by
    simpa only [Polynomial.eval_one] using isQueryBounded_queryOpenEnv 3 0 {1, 2} k bs⟩⟩
    unaryDraw isPPTOn_unaryDraw
  have hsep := eval_forgeAuthGMW3_separates {1, 2} (i := 0) (by decide) S
  refine not_negligible_const one_ne_zero (negligible_of_le hneg fun k => le_of_eq ?_)
  simp only [Computational.sampled, (hsep _ _).1, (hsep _ _).2, PMF.bind_const]
  simp [Game.advantage, Game.succProbability]

end CslibFrontierTests.Crypto.AuthGMWWordOfHCom2OTTests
