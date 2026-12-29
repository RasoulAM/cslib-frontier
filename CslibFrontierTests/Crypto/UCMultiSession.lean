/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.AgreedBit
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.PolyTime
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.ProtocolPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.RelayExec
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.RelayInvariant
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.RelayPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.SimOne
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBCExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfHCom2ExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.HybridEquiv
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWWordOfDolevStrongBitOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBitOTExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.PolyTimeSFEDolevStrong
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.PolyTimeSFEDolevStrongBitOT
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast.MultiWordSteps
import CslibFrontier.Crypto.Protocols.UC.MultiSession
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.HetTwoSlot
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Set.Finite.List

/-!
# Multi-session UC composition tests

* `CslibFrontierTests.Crypto.UCMultiSession`: two-session composition of a faulty relay.
* `CslibFrontierTests.Crypto.UCMultiHComExecCut`: execution-capped emulation of the `n`-party
  homomorphic commitment `fMultiHComWord` over pairwise `fHCom2Word` sessions (#1212, #10521).
* `CslibFrontierTests.Crypto.UCMultiHComWordOfBitOTExecCut`: execution-capped emulation of
  `fMultiHComWord` directly over pairwise 1-out-of-2 bit OT (`fot Bool`) (#1212, #10521).
* `CslibFrontierTests.Crypto.UCAuthGMWWordOfBC`: explicit-broadcast authenticated-GMW protocol
  `authGMWWordProtocolOfBC` over slot-`0` `fMultiBCWord`, covering slot layout, key/view laws,
  `AuthGMWBroadcast` agreement and isolation, concrete `UC.exec` broadcast delivery and pre-`recv`
  separation from `authGMWWordProtocol`, strict-PPT / `PolyBounded` witnesses, relay and `n = 1`
  exact execution equalities (plus the `n = 1` relay-sharpness witness), simulator steadiness and
  strict-PPT certificates (including `singleSlotSim` slot-`0` replacement), concrete and asymptotic
  `EmulatesOn` closeouts with an interactive `(κ, z)`-reading strict-PPT environment across
  `n = 1, 2, 3` and honest/partial/dishonest-majority/all-corrupt subsets, and negative/refutation
  witnesses (broken-protocol `¬ Computational.EmulatesOn`, zero-state `RuntimeBudget` rejection,
  non-negligible error at `cap κ = 2 ^ κ`, and invalid `RelayInv`) (#1212).
* `CslibFrontierTests.Crypto.UCAuthGMWWordOfBCExecCut`: `Computational.Profile.execCut` target
  hardening for explicit-broadcast `authGMWWordProtocolOfBC`, covering non-vacuity across
  `n = 1, 2, 3` and arbitrary `C` (at `bcCap`, `cap = 0`, super-polynomial `2 ^ κ`, and doubly
  exponential `2 ^ (2 ^ κ)` on ideal caps), a concrete non-steady `stashAdv` witness for
  `isPPT_ideal_exec_authGMWWordOfBC_execCut` and `isPPT_real_exec_authGMWWordOfBC_execCut`, and
  echo-doubling separation confirming `authGMWExecCutTarget` rejects uncapped doubling adversaries
  (#1212, #10521).
* `CslibFrontierTests.Crypto.UCAuthGMWWordOfHCom2ExecCut`: `Computational.Profile.execCut` target
  hardening for `authGMWWordProtocolOfHCom2` over `(fHCom2Word, fHComMulWord)`, exercising every
  exported declaration with a `(κ, z)`-scaling environment (unbounded in each argument), pointwise
  and asymptotic non-vacuity across `n = 0, 1, 2, 3` and arbitrary `C`, super-polynomial `2 ^ κ`
  and doubly exponential `2 ^ (2 ^ κ)` schedules, a concrete non-steady adversary witness failing
  `SteadyAdversaryAdmissible`, and `#10521` echo-doubling separation (#1212, #10521).
* `CslibFrontierTests.Crypto.UCMaliciousGMWWordOfDolevStrongBitOT`: broadcast-free,
  pairwise-commitment-free `n`-party malicious GMW over two local
  `DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool`, exercising every
  exported declaration with port round-trips, dual-slot expansion, `n ≤ 1` exactness, sharp
  error-bound ordering, threshold/call-budget acceptance and rejection, non-steady `(κ, z)`-scaling
  `ExecCap` and closed `IsPPT` laws, `#10521` echo-doubling separation, and broken-protocol
  refutation (#1212, #10521).
* `CslibFrontierTests.Crypto.UCPolyTimeSFEDolevStrong`: direct `fsfePolyTime` lifting for
  broadcast-free threshold Dolev–Strong `n`-party malicious GMW (`PolyTimeSFEDolevStrong`) and
  shared `witness_fsfeCircuitFamily_fsfePolyTime` transport (`PolyTimeSFE`), exercising scaling
  inputs and outputs, dummy-adversary `Profile.execCut` witnesses, `n = 1` and `t = n - 1`
  boundaries, slot-`0` `DolevStrong.fMultiSyncSigWord` expansion, threshold rejection, non-steady
  above-threshold closed `IsPPT` laws, `#10521` echo-doubling separation, and broken-protocol
  refutation (#1212, #5285, #10521).
* `CslibFrontierTests.Crypto.UCPolyTimeSFEDolevStrongBitOT`: direct `fsfePolyTime` lifting for
  broadcast-free, commitment-free threshold Dolev–Strong and bit-OT `n`-party malicious GMW
  (`PolyTimeSFEDolevStrongBitOT`), exercising scaling and asymmetric widths, negligible
  call-indexed error, dummy-adversary `Profile.execCut` witnesses, uncapped and `Profile.execCut`
  `EmulatesOn`, call-indexed `ConcreteWitness` bounds and `ConcreteEmulates`, dual-slot
  `DolevStrong.fMultiSyncSigWord` expansion, `n = 1` and `t = n - 1` boundaries, threshold and
  call-budget rejection, non-steady above-threshold closed `IsPPT` laws, `#10521` echo-doubling
  separation, and broken-protocol refutation (#1212, #5285, #10521).
-/

namespace CslibFrontierTests.Crypto.UCMultiSession
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open OracleComp (IsCostBounded)
open scoped NNReal

/-- Per-session state tracking the last latched `true` value. -/
structure RelayState : Type where
  /-- Last latched Boolean output (`some true` once triggered). -/
  last : Option Bool := none
  deriving DecidableEq

private def relayStep (b : Bool) (s : RelayState) : Option Bool × RelayState :=
  if b then (some true, { last := some true }) else (s.last, s)

/-- Ideal relay (`n = 2` parties): `b = true` latches `some true`; `b = false` reads `s.last`. -/
def idealRelay : IdealFunctionality 2 Bool Bool Unit Unit where
  State := RelayState; init := fun _ _ => pure { last := none }
  onInput := fun _ b s => pure (relayStep b s); onBackdoor := fun () s => pure ((), s)

/-- Faulty relay (`n = 2` parties): flips each party input `b` with prob `1 / 2 ^ (κ + 1)`. -/
def faultyRelay : Protocol 2 Bool Bool Unit Unit := fun κ _ =>
  { State := RelayState, init := pure { last := none }, handle
      | .inl (_, b) => fun s => ProbOracleComp.sample (ProbComp.unifFin (2 ^ (κ + 1) - 1)) >>=
          fun r => pure (relayStep (if r.val = 0 then !b else b) s)
      | .inr () => fun s => pure ((), s) }

/-- Two-session outer hybrid (`m = 2, n = 2`) returning the conjunction of both sessions. -/
def orOuter : MultiHybridProtocol 2 2 Bool Bool Unit Unit Bool Bool := fun _ _ =>
  { State := Unit, init := pure (), handle
      | .inl (p, b) => fun s => ProbOracleComp.query ⟨0, p, b⟩ >>= fun x₀ =>
          ProbOracleComp.query ⟨1, p, b⟩ >>= fun x₁ =>
            pure (some (x₀.getD false && x₁.getD false), s)
      | .inr () => fun s => pure ((), s) }

/-- Distinguisher activating party `p` with `true` and checking if conjunction dropped. -/
def zOr (p : Fin 2) : Environment 2 Bool Bool
    (RoutedNetQ 2 Bool (MultiNetQ 2 Unit (RoutedNetQ 2 Bool Unit)))
    (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)) := fun _ _ =>
  ProbOracleComp.query (Sum.inl (p, true)) >>= fun res => pure (!(res.getD false))

theorem idealRelay_polyBounded : idealRelay.toProtocol.PolyBounded 1 := fun _ _ =>
  ⟨(IsCostBounded.pure _ 0).mono (by simp),
    fun q _ => by cases q <;> exact (IsCostBounded.pure _ 0).mono (by simp)⟩

theorem faultyRelay_polyBounded : faultyRelay.PolyBounded 1 := fun κ _ =>
  ⟨(IsCostBounded.pure _ 0).mono (by simp), fun q _ => by cases q with
    | inl _ => exact ((Machine.isQueryBounded_sample (IsCostBounded.query (2 ^ (κ + 1) - 1))).bind
        fun _ => IsCostBounded.pure _ 0).mono (by simp)
    | inr _ => exact (IsCostBounded.pure _ 0).mono (by simp)⟩

theorem orOuter_polyBounded : orOuter.PolyBounded 2 := fun _ _ =>
  ⟨(IsCostBounded.pure _ 0).mono (by simp), fun q _ => by cases q with
    | inl pb => exact ((IsCostBounded.query (Sum.inr (⟨0, pb.1, pb.2⟩ : SubSessionCall 2 2 Bool)))
        |>.bind fun _ => (IsCostBounded.query (Sum.inr (⟨1, pb.1, pb.2⟩ : SubSessionCall 2 2 Bool)))
        |>.bind fun _ => IsCostBounded.pure _ 0).mono (by simp)
    | inr _ => exact (IsCostBounded.pure _ 0).mono (by simp)⟩

theorem zOr_polyBounded (p : Fin 2) : (zOr p).PolyBounded 1 := fun _ _ =>
  ((IsCostBounded.query (Sum.inr (Sum.inl (p, true)))).bind fun _ =>
    IsCostBounded.pure _ 0).mono (by simp)

/-- State-isolation test: writing `true` in session `0` leaves session `1` at `none`. -/
example : ((sessionRouter (∅ : Finset (Fin 2)) (fun _ => idealRelay.toProtocol 0 ∅)).run do
      let _ ← ProbOracleComp.query ⟨(0 : Fin 2), Sum.inl ((0 : Fin 2), true)⟩
      let r₁ ← ProbOracleComp.query ⟨(1 : Fin 2), Sum.inl ((0 : Fin 2), false)⟩
      let r₀ ← ProbOracleComp.query ⟨(0 : Fin 2), Sum.inl ((0 : Fin 2), false)⟩
      pure (r₁, r₀)).eval = PMF.pure (none, some true) := by
  simp only [Machine.run, Machine.link, sessionRouter, hetSessionRouter, corruptRouter, idealRelay,
    IdealFunctionality.toProtocol, relayStep, SSP.parFinDep,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.closeProgram_map,
    Machine.closeProgram_bind, OracleComp.pi,
    pure_bind, ProbComp.eval_map, ProbComp.eval_bind]
  simp [StateT.run, ProbOracleComp.sample_pure, Machine.runFrom_pure, Machine.closeProgram_pure,
    ProbComp.eval_pure, Fin.cons_zero, Function.update_self, Function.update_of_ne]

private abbrev faultyR (C : Finset (Fin 2)) (κ : ℕ) := corruptRouter C (faultyRelay κ C)
private abbrev idealR (C : Finset (Fin 2)) (κ : ℕ) := corruptRouter C (idealRelay.toProtocol κ C)

private theorem advantage_corruptRouter_faulty_ideal_le (C : Finset (Fin 2)) (κ q : ℕ)
    (prog : ProbOracleComp (protocolSpec 2 Bool Bool (RoutedNetQ 2 Bool Unit)
      (RoutedNetR Bool Unit)) Bool) (hq : OracleComp.IsQueryBounded prog q) (s : RelayState) :
    Game.advantage (Prod.fst <$> Machine.closeProgram ((faultyR C κ).runFrom prog s)).eval
        (Prod.fst <$> Machine.closeProgram ((idealR C κ).runFrom prog s)).eval ≤
      (q : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ (κ + 1)) := by
  induction hq generalizing s with
  | pure a _ =>
    simp only [faultyR, idealR, corruptRouter, faultyRelay, idealRelay,
      IdealFunctionality.toProtocol, Machine.runFrom_pure, Machine.closeProgram_pure,
      Game.advantage_self]; exact zero_le
  | liftBind e cont n _ ih =>
    change Game.advantage (Prod.fst <$> Machine.closeProgram ((faultyR C κ).runFrom
      (OracleComp.query e >>= cont) s)).eval (Prod.fst <$> Machine.closeProgram
      ((idealR C κ).runFrom (OracleComp.query e >>= cont) s)).eval ≤ _
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      show (faultyR C κ).runFrom (OracleComp.query e >>= cont) s = (faultyR C κ).runFrom
        (OracleComp.query e) s >>= fun x => (faultyR C κ).runFrom (cont x.1) x.2 by
        dsimp only [faultyR, corruptRouter, faultyRelay]; rw [Machine.runFrom_bind],
      show (idealR C κ).runFrom (OracleComp.query e >>= cont) s = (idealR C κ).runFrom
        (OracleComp.query e) s >>= fun x => (idealR C κ).runFrom (cont x.1) x.2 by
        dsimp only [idealR, corruptRouter, idealRelay, IdealFunctionality.toProtocol]
        rw [Machine.runFrom_bind]]
    have hstep : ∀ {α : Type} (out : Option Bool → α) (pb : Fin 2 × Bool) (k : α × RelayState →
        ProbOracleComp _ Bool), (∀ x, Game.advantage (Prod.fst <$> Machine.closeProgram
          ((faultyR C κ).runFrom (k x) x.2)).eval (Prod.fst <$> Machine.closeProgram
          ((idealR C κ).runFrom (k x) x.2)).eval ≤ (n : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ (κ + 1))) →
        Game.advantage (Prod.fst <$> Machine.closeProgram (ProbOracleComp.sample (ProbComp.unifFin
          (2 ^ (κ + 1) - 1)) >>= fun r => let x := (out (relayStep (if r.val = 0 then !pb.2
            else pb.2) s).1, (relayStep (if r.val = 0 then !pb.2 else pb.2) s).2)
          (faultyR C κ).runFrom (k x) x.2)).eval (Prod.fst <$> Machine.closeProgram
          ((idealR C κ).runFrom (k (out (relayStep pb.2 s).1, (relayStep pb.2 s).2))
          (relayStep pb.2 s).2)).eval ≤
          (n : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ (κ + 1)) + (1 : ℝ≥0) / 2 ^ (κ + 1) := by
      intro α out pb k hk
      let mid : Game := (Prod.fst <$> Machine.closeProgram ((faultyR C κ).runFrom
        (k (out (relayStep pb.2 s).1, (relayStep pb.2 s).2)) (relayStep pb.2 s).2)).eval
      refine (Game.advantage_triangle _ mid _).trans ?_; rw [add_comm ((n : ℝ≥0) * _)]
      refine add_le_add ?_ (hk (out (relayStep pb.2 s).1, (relayStep pb.2 s).2))
      simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_map,
        map_bind, ProbComp.eval_bind, ProbComp.eval_unifFin]
      refine (Game.advantage_bind_uniformOfFintype_of_ne_le 0 _ mid fun r hr => ?_).trans_eq ?_
      · have hne : r.val ≠ 0 := by simpa using Fin.val_ne_of_ne hr
        dsimp only [mid]; simp only [hne, ↓reduceIte, ProbComp.eval_map]
      · simp [Fintype.card_fin, Nat.sub_add_cancel (Nat.one_le_pow (κ + 1) 2 (by decide)),
          one_div]
    cases e with
    | inl k =>
      rw [show ((faultyR C κ).runFrom (OracleComp.query (.inl k)) s >>= fun x =>
          (faultyR C κ).runFrom (cont x.1) x.2) = ProbOracleComp.sample (ProbComp.unifFin k) >>=
          fun a => (faultyR C κ).runFrom (cont a) s by
          dsimp only [faultyR, corruptRouter, faultyRelay]; rw [Machine.runFrom_call]
          simp [Machine.handler, StateT.run_lift, bind_pure_comp, bind_map_left],
        show ((idealR C κ).runFrom (OracleComp.query (.inl k)) s >>= fun x =>
          (idealR C κ).runFrom (cont x.1) x.2) = ProbOracleComp.sample (ProbComp.unifFin k) >>=
          fun a => (idealR C κ).runFrom (cont a) s by
          dsimp only [idealR, corruptRouter, idealRelay, IdealFunctionality.toProtocol]
          rw [Machine.runFrom_call]
          simp [Machine.handler, StateT.run_lift, bind_pure_comp, bind_map_left]]
      simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_map,
        map_bind, ProbComp.eval_bind]
      refine Game.advantage_bind_le_nnreal _ _ _ fun a => ?_
      simpa [ProbComp.eval_map] using
        (ih a s).trans (le_add_of_nonneg_right (by positivity : (0 : ℝ≥0) ≤ 1 / 2 ^ (κ + 1)))
    | inr eq =>
      change Game.advantage (Prod.fst <$> Machine.closeProgram ((faultyR C κ).runFrom
        (ProbOracleComp.query eq) s >>= fun x => (faultyR C κ).runFrom (cont x.1) x.2)).eval
        (Prod.fst <$> Machine.closeProgram ((idealR C κ).runFrom (ProbOracleComp.query eq) s >>=
        fun x => (idealR C κ).runFrom (cont x.1) x.2)).eval ≤ _
      rcases eq with pb | (pb | u)
      · by_cases hC : pb.1 ∈ C
        · simp only [faultyR, idealR, corruptRouter, faultyRelay, idealRelay,
            IdealFunctionality.toProtocol, Machine.runFrom_query, hC, ↓reduceIte, StateT.run]
          exact (ih none s).trans (le_add_of_nonneg_right (by positivity))
        · simp only [faultyR, idealR, corruptRouter, faultyRelay, idealRelay,
            IdealFunctionality.toProtocol, Machine.runFrom_query, hC, ↓reduceIte, StateT.run,
            bind_pure_comp, bind_map_left, ProbOracleComp.sample_pure, pure_bind]
          exact hstep id pb (fun x => cont x.1) fun x => ih x.1 x.2
      · by_cases hC : pb.1 ∈ C
        · simp only [faultyR, idealR, corruptRouter, routeNet, faultyRelay, idealRelay,
            IdealFunctionality.toProtocol, Machine.runFrom_query, hC, ↓reduceIte, StateT.run,
            bind_pure_comp, ProbOracleComp.sample_pure]
          exact hstep Sum.inl pb (fun x => cont x.1) fun x => ih x.1 x.2
        · simp only [faultyR, idealR, corruptRouter, routeNet, faultyRelay, idealRelay,
            IdealFunctionality.toProtocol, Machine.runFrom_query, hC, ↓reduceIte, StateT.run]
          exact (ih (.inl none) s).trans (le_add_of_nonneg_right (by positivity))
      · simp only [faultyR, idealR, corruptRouter, routeNet, faultyRelay, idealRelay,
          IdealFunctionality.toProtocol, Machine.runFrom_query, StateT.run,
          ProbOracleComp.sample_pure]
        exact (ih (.inr ()) s).trans (le_add_of_nonneg_right (by positivity))

theorem faultyRelay_emulatesDummyWithin : EmulatesDummyWithin faultyRelay idealRelay.toProtocol 1
    (fun pZ κ => ((pZ.eval κ : ℕ) : ℝ≥0) / 2 ^ (κ + 1)) := by
  refine ⟨dummyAdversary 2 _ _, dummyAdversary_polyBounded 2 _ _, fun C Z pZ hZ κ z => ?_⟩
  simp only [advantage, exec_dummyAdversary, Machine.run, Machine.link, corruptRouter, faultyRelay,
    idealRelay, IdealFunctionality.toProtocol, ProbOracleComp.sample_pure, pure_bind,
    Machine.closeProgram_map]
  exact (advantage_corruptRouter_faulty_ideal_le C κ (pZ.eval κ) (Z κ z) (hZ κ z)
    { last := none }).trans (le_of_eq (by simp [div_eq_mul_inv]))

theorem faultyRelay_realizes : Realizes faultyRelay idealRelay := by
  refine faultyRelay_emulatesDummyWithin.emulatesWithin.emulates fun pA pZ => ?_
  have hneg : Negligible fun κ => (((absorbPoly pZ pA).eval κ : ℕ) : ℝ≥0) * ((2⁻¹ : ℝ≥0) ^ κ) := by
    negligible
  intro k; simpa [div_eq_mul_inv, pow_succ, mul_inv, mul_left_comm, mul_comm, mul_assoc] using
    (hneg k).const_mul (2⁻¹ : ℝ≥0)

/-- Multi-session composition (`m = 2, n = 2`) for `orOuter` and `faultyRelay` vs `idealRelay`. -/
theorem composeMulti_orOuter_realizes :
    Emulates (composeMulti orOuter faultyRelay) (composeMulti orOuter idealRelay.toProtocol) :=
  Realizes.composeMulti orOuter_polyBounded faultyRelay_polyBounded idealRelay_polyBounded
    faultyRelay_realizes

/-- `EmulatesDummyWithin.composeMulti` at `m = 2`, with its explicit `2 • ε` bound. -/
theorem composeMulti_orOuter_emulatesDummyWithin :
    EmulatesDummyWithin (composeMulti orOuter faultyRelay)
      (composeMulti orOuter idealRelay.toProtocol) (Polynomial.C 2 * 1 + 1) (fun pZ κ =>
        2 • ((((sessionHopPoly 2 pZ 2 1 1 1).eval κ : ℕ) : ℝ≥0) / 2 ^ (κ + 1))) := by
  -- Elaborate without the expected type to avoid a whnf timeout unifying `m • ε` at `m = 2`.
  have h := EmulatesDummyWithin.composeMulti orOuter_polyBounded faultyRelay_polyBounded
    idealRelay_polyBounded faultyRelay_emulatesDummyWithin
  exact h

/-- Non-vacuity witness at `κ = 0`, `C = ∅`, and `C = {0}`: `3 / 4 > 1 / 2` and `≤ 2 • (1 / 2)`. -/
theorem composeMulti_orOuter_nonvacuity (C : Finset (Fin 2)) (p : Fin 2) (hp : p ∉ C) :
    let adv := advantage (composeMulti orOuter faultyRelay) (composeMulti orOuter
      idealRelay.toProtocol) (dummyAdversary 2 _ _) (multiHybridSim fun _ => dummyAdversary 2 _ _)
      C (zOr p) 0 []
    adv = 3 / 4 ∧ (1 / 2 : ℝ≥0) < adv ∧ adv ≤ 2 • (1 / 2 : ℝ≥0) := by
  have habs : absorbMultiHybrid C orOuter (zOr p) 0 [] = (ProbOracleComp.query ⟨(0 : Fin 2),
      Sum.inl (p, true)⟩ >>= fun x₀ => ProbOracleComp.query ⟨(1 : Fin 2), Sum.inl (p, true)⟩ >>=
        fun x₁ => pure (!(x₀.getD false && x₁.getD false))) := by
    dsimp only [absorbMultiHybrid, pkgAbsorbHetMultiHybrid, zOr, orOuter, Machine.link,
      routeCorrupt, pkgMultiHybridWrap, liftHetMultiParty]
    rw [ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query]
    dsimp only [StateT.run]; simp only [hp, ↓reduceIte, map_bind]
    erw [OracleComp.interpret_bind, OracleComp.interpret_query]
    dsimp only [OracleComp.sumHandler]; erw [bind_assoc]
  have hid : (exec (composeMulti orOuter idealRelay.toProtocol) (multiHybridSim
      fun _ => dummyAdversary 2 _ _) C (zOr p) 0 []).eval true = 0 := by
    rw [eval_exec_composeFamily_multiHybridSim, habs]
    dsimp only [Machine.run, Machine.link, SSP.parFinDep, execMachine,
      dummyAdversary, liftAdversary]
    rw [Machine.liftRight_id]
    simp only [Machine.comp, Machine.id, corruptRouter, idealRelay, IdealFunctionality.toProtocol,
      relayStep, hp, ↓reduceIte, OracleComp.pi, ProbOracleComp.sample_pure, StateT.run,
      StateT.run_lift, bind_pure_comp, Machine.runFrom_bind, Machine.runFrom_map,
      Machine.runFrom_query, map_pure, Machine.closeProgram_pure, ProbComp.eval_pure,
      Equiv.prodAssoc_apply, Prod.map_apply, id_eq, Function.update_of_ne (Fin.zero_ne_one.symm),
      Option.getD_some, Bool.and_self, Bool.not_true, PMF.pure_apply, Bool.true_eq_false]
  have hreal : (exec (composeMulti orOuter faultyRelay) (dummyAdversary 2 _ _) C (zOr p) 0 []).eval
      true = 3 / 4 := by
    rw [exec_composeFamily_dummy, habs]
    simp only [Machine.run, Machine.link, sessionRouter, hetSessionRouter, corruptRouter,
      faultyRelay, relayStep, SSP.parFinDep, Machine.runFrom_bind, Machine.runFrom_map,
      Machine.runFrom_query, OracleComp.pi,
      ProbOracleComp.sample_pure, pure_bind, map_pure, map_bind, Functor.map_map, hp, ↓reduceIte,
      StateT.run, bind_pure_comp, Fin.cons_zero, bind_map_left, Machine.closeProgram_bind,
      Machine.closeProgram_map, Machine.closeProgram_sample, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_unifFin, Prod.map_apply, id_eq, Function.update_of_ne (Fin.zero_ne_one.symm)]
    trans (2 : ENNReal)⁻¹ * (2⁻¹ + 2⁻¹) + 2⁻¹ * 2⁻¹
    · simp only [PMF.bind_apply, PMF.map_apply, Probability.PMF.uniformOfFintype_apply,
        Fintype.card_fin, tsum_fintype]; simp [Fin.sum_univ_succ]
    · rw [ENNReal.inv_two_add_inv_two, mul_one]
      simpa [ENNReal.coe_div] using congrArg ((↑) : ℝ≥0 → ENNReal)
        (by norm_num : (2⁻¹ + 2⁻¹ * 2⁻¹ : ℝ≥0) = 3 / 4)
  have hadv : advantage (composeMulti orOuter faultyRelay) (composeMulti orOuter
      idealRelay.toProtocol) (dummyAdversary 2 _ _) (multiHybridSim fun _ => dummyAdversary 2 _ _)
      C (zOr p) 0 [] = 3 / 4 := by
    simp only [advantage, Game.advantage, Game.succProbability, hid, hreal, ENNReal.toNNReal_div,
      ENNReal.toNNReal_ofNat]; norm_num
  exact ⟨hadv, by rw [hadv]; norm_num, by rw [hadv, ← NNReal.coe_le_coe]; norm_num⟩

example : advantage (composeMulti orOuter faultyRelay) (composeMulti orOuter idealRelay.toProtocol)
    (dummyAdversary 2 _ _) (multiHybridSim fun _ => dummyAdversary 2 _ _) ∅ (zOr 0) 0 [] = 3 / 4 :=
  (composeMulti_orOuter_nonvacuity ∅ 0 (by simp)).1

example : advantage (composeMulti orOuter faultyRelay) (composeMulti orOuter idealRelay.toProtocol)
    (dummyAdversary 2 _ _) (multiHybridSim fun _ => dummyAdversary 2 _ _) {0} (zOr 1) 0 [] =
      3 / 4 :=
  (composeMulti_orOuter_nonvacuity {0} 1 (by simp)).1

end CslibFrontierTests.Crypto.UCMultiSession

/-!
## Execution-capped emulation of `fMultiHComWord` (#1212, #10521)

External checks of `AuthGMWMultiParty.MultiHComExecCut`: a positive run at `n = 3`,
`cap κ = κ + 2`, and dishonest majority `C = {0, 1}`; emulation over an arbitrary control port at
`n = 1, 3`; and a separation in which the uncapped target admits a simulator and an environment that
`multiHComExecCutTarget` rejects.
-/

namespace CslibFrontierTests.Crypto.UCMultiHComExecCut

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Encoding Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-- Interactive environment in which honest party `2` commits its auxiliary bit at slot `κ`. Through
the adversary, it schedules the pairwise commitments of party `2` and sends a commitment of corrupt
party `0` into the first pairwise session. It then polls slot `κ` of party `0` as party `2`. -/
private def slotPollEnv :
    Environment 3 (MultiHComInput 3) (MultiHComOutput 3) (MultiHComRealQ 3) (MultiHComRealR 3) :=
  fun κ z => do
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ (MultiHComRealQ 3) (MultiHComRealR 3))
    (.inl ((2 : Fin 3), .commit κ (z.headD false)))
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ (MultiHComRealQ 3) (MultiHComRealR 3))
    (.inr (.inr (.outer (.commitData 2 κ))))
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ (MultiHComRealQ 3) (MultiHComRealR 3))
    (.inr (.inr (.sub (0 : Fin 3) (.inl ((0 : Fin 3), .commit κ true)))))
  let o ← ProbOracleComp.query (spec := execSpec 3 _ _ (MultiHComRealQ 3) (MultiHComRealR 3))
    (.inl ((2 : Fin 3), .queryCommit 0 κ))
  pure (o.isSome || z.headD false)

section Queries

variable {γ : Type} {enc : γ ↪ List Bool} {id : γ → ℕ}

private theorem computable_party_query {x : γ → MultiHComInput 3}
    (hx : ComputableInPolyTime x enc (encMultiHComInput 3)) (i : Fin 3) :
    ComputableInPolyTime (fun a => (multiHComPartyPort 3).query (i, x a)) enc encBits :=
  ((ComputableInPolyTime.const i).prod hx).encoding_comp

private theorem computable_commitData_query (hid : ComputableInPolyTime id enc encNat) :
    ComputableInPolyTime (fun a =>
      (multiHComRealNetPort 3).query (.inr (.outer (.commitData 2 (id a))))) enc encBits :=
  (ComputableInPolyTime.bitsAppend (.const [true, false, false])
    ((ComputableInPolyTime.const (2 : Fin 3)).prod hid).encoding_comp).of_enc_eq fun _ => rfl

private theorem computable_subCommit_query (hid : ComputableInPolyTime id enc encNat) :
    ComputableInPolyTime (fun a => (multiHComRealNetPort 3).query
      (.inr (.sub (0 : Fin 3) (.inl ((0 : Fin 3), .commit (id a) true))))) enc encBits := by
  have hx : ComputableInPolyTime (fun a => HComInput.commit (id a) true) enc encHComInput :=
    (ComputableInPolyTime.bitsCons (.const false) (hid.prod (.const true)).encoding_comp).of_enc_eq
      fun _ => rfl
  have hs := (ComputableInPolyTime.sumInl (encProd (encFinEnum (Fin 3)) encHComInput)
    encHCom2Backdoor).comp ((ComputableInPolyTime.const (0 : Fin 3)).prod hx)
  exact (ComputableInPolyTime.bitsAppend (.const [true, true])
    ((ComputableInPolyTime.const (0 : Fin 3)).prod hs).encoding_comp).of_enc_eq fun _ => rfl

end Queries

private theorem slotPollEnv_isPPT :
    slotPollEnv.IsPPT (multiHComPartyPort 3) (multiHComRealNetPort 3) := by
  let iE := WordInterface.exec (multiHComPartyPort 3) (multiHComRealNetPort 3)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hid : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encNat := by
    realize_ppt
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_party_query (computable_multiHComInput_commit hid hb) 2) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (computable_commitData_query hid) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (computable_subCommit_query hid) hlim
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_party_query (computable_multiHComInput_queryCommit (.const 0) hid) 2) hlim
  have _ := (multiHComPartyPort 3).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((multiHComPartyPort 3).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.seq (hq₄.bind_with
    (second := fun e u => pure (((multiHComPartyPort 3).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn)))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [slotPollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem slotPollEnv_cost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (multiHComPartyPort 3) (multiHComRealNetPort 3)).requestCost
        (slotPollEnv κ z) (B (κ, z)) := by
  have hid : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) (encProd encUnary encBits)
      encNat := by realize_ppt
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
      (encProd encUnary encBits) encBool := by realize_ppt
  have _ := computable_party_query (computable_multiHComInput_commit hid hb) 2
  have _ := computable_commitData_query hid
  have _ := computable_subCommit_query hid
  have _ := computable_party_query (computable_multiHComInput_queryCommit (.const 0) hid) 2
  exact ⟨fun p =>
      ((multiHComPartyPort 3).query ((2 : Fin 3), .commit p.1 (p.2.headD false))).length + 1 +
      (((multiHComRealNetPort 3).query (.inr (.outer (.commitData 2 p.1)))).length + 1 +
      (((multiHComRealNetPort 3).query
        (.inr (.sub (0 : Fin 3) (.inl ((0 : Fin 3), .commit p.1 true))))).length + 1 +
      (((multiHComPartyPort 3).query ((2 : Fin 3), .queryCommit 0 p.1)).length + 1 + 0))),
    by realize_ppt, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Positive check at `n = 3`, `cap κ = κ + 2`, dishonest majority `C = {0, 1}`: the dummy adversary
and `slotPollEnv` are admitted by `multiHComExecCutSource`, the dummy and composed simulators
satisfy the execution-capped target, all three untruncated executions have strict-PPT output laws,
and the sampled advantage for the growing sampler `1 ^ κ` is negligible and pointwise at most
`multiHComErr 3 cap C κ`. -/
private example :
    let cap : ℕ → ℕ := fun κ => κ + 2
    let D := dummyAdversary 3 (MultiHComRealQ 3) (MultiHComRealR 3)
    let C : Finset (Fin 3) := {0, 1}
    let port := multiHComRealNetPort 3
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (multiHComExecCutSource 3 port).Eligible port D ∧
    (multiHComExecCutSource 3 port).Tests (multiHComPartyPort 3) port D C slotPollEnv ∧
    (multiHComExecCutTarget 3 cap port).Tests (multiHComPartyPort 3) port
      (multiHComSimWord 3 cap) C slotPollEnv ∧
    (multiHComExecCutTarget 3 cap port).Tests (multiHComPartyPort 3) port
      (compSim (multiHComSimWord 3 cap) D) C slotPollEnv ∧
    IsPPT encBool (fun κ z => exec (fMultiHComWord 3 cap).toProtocol (multiHComSimWord 3 cap) C
      slotPollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (fMultiHComWord 3 cap).toProtocol
      (compSim (multiHComSimWord 3 cap) D) C slotPollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (multiHComWordProtocol 3 cap) D C slotPollEnv κ z) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (multiHComWordProtocol 3 cap) D C slotPollEnv) draw κ)
      (Computational.sampled (exec (fMultiHComWord 3 cap).toProtocol (multiHComSimWord 3 cap) C
        slotPollEnv) draw κ)) ∧
    ∀ κ, advantage (multiHComWordProtocol 3 cap) (fMultiHComWord 3 cap).toProtocol D
      (compSim (multiHComSimWord 3 cap) D) C slotPollEnv κ (encUnary κ) ≤
        multiHComErr 3 cap C κ := by
  intro cap D C port draw
  have hcap : ComputableInPolyTime cap encUnary encNat := by realize_ppt
  have hpoly : PolynomiallyBounded cap := by fun_prop
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  have hD : (multiHComExecCutSource 3 port).Eligible port D := multiHComSource_eligible_dummy 3
  have hZ : (multiHComExecCutSource 3 port).Tests (multiHComPartyPort 3) port D C slotPollEnv :=
    ⟨slotPollEnv_isPPT, slotPollEnv_cost⟩
  have hdummy := multiHComWord_execCut_dummy_witness_of_implicitBroadcast 3 hcap hpoly
  exact ⟨hD, hZ, hdummy.carry C slotPollEnv hZ,
    (multiHComWord_execCut_admissible_witness_of_implicitBroadcast 3 hcap hpoly port hD).carry C
      slotPollEnv hZ,
    hdummy.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex (multiHComIn 3))
      (fMultiHComWord_isPPT 3 hcap).toProtocol hZ,
    isPPT_ideal_exec_multiHComWord_execCut 3 hcap port hD C hZ,
    isPPT_real_exec_multiHComWord_execCut 3 hcap port hD C hZ,
    hdummy.close C slotPollEnv hZ draw hdraw,
    fun κ => advantage_multiHComWord_compSim_le cap D C slotPollEnv κ (encUnary κ)⟩

/-- Emulation into the execution-capped target over an arbitrary control port at the boundary
`n = 1` (no pairwise sessions) and at `n = 3`, for the capacity `cap κ = κ + 2`. -/
private example {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiHComPartyPort 1) control (multiHComExecCutSource 1 control)
      (multiHComExecCutTarget 1 (fun κ => κ + 2) control)
      (multiHComWordProtocol 1 fun κ => κ + 2) (fMultiHComWord 1 fun κ => κ + 2).toProtocol ∧
    Computational.EmulatesOn (multiHComPartyPort 3) control (multiHComExecCutSource 3 control)
      (multiHComExecCutTarget 3 (fun κ => κ + 2) control)
      (multiHComWordProtocol 3 fun κ => κ + 2) (fMultiHComWord 3 fun κ => κ + 2).toProtocol :=
  have hcap : ComputableInPolyTime (fun κ => κ + 2) encUnary encNat := by realize_ppt
  have hpoly : PolynomiallyBounded fun κ => κ + 2 := by fun_prop
  ⟨multiHComWord_emulatesOn_execCut_admissible_of_implicitBroadcast 1 hcap hpoly control,
    multiHComWord_emulatesOn_execCut_admissible_of_implicitBroadcast 3 hcap hpoly control⟩

/-- The replies of `fMultiHComWord 3 cap` have no global length bound: once an opening of `ids` has
been delivered to party `2`, `queryOpen 1 ids` echoes `ids`. This is why `Computational.ProtocolCap`
remains an obligation in `Computational.Profile.tests_execCut_iff`. -/
private example (cap : ℕ → ℕ) :
    ¬ Machine.IsReplyBounded (fMultiHComWord 3 cap).toProtocol WordInterface.empty
      (WordInterface.protocol (multiHComPartyPort 3) (multiHComBackPort 3)) := by
  rintro ⟨bound, _, hbound⟩
  let p : PPTParam 3 := ⟨0, 0, ∅⟩
  let ids : List ℕ := List.replicate (bound p + 1) 0
  let st : MultiHComWordState :=
    { cap := cap 0, opened := [((1, ids), false)], openDelivered := [(1, ids, 2)] }
  have hrun : (((fMultiHComWord 3 cap).toProtocol 0 ∅).handle (.inl (2, .queryOpen 1 ids))).run st =
      pure (some (.openedLin 1 ids false), st) := by
    simp [fMultiHComWord, IdealFunctionality.toProtocol, StateT.run, MultiHComWordState.stepInput,
      st]
  let res : protocolSpec 3 (MultiHComInput 3) (MultiHComOutput 3) (MultiHComBackdoor 3)
      (Option (MultiHComOutput 3)) (.inl (2, .queryOpen 1 ids)) ×
        ((fMultiHComWord 3 cap).toProtocol 0 ∅).State :=
    (some (.openedLin 1 ids false), st)
  have hpure : res ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
      (pure res)) := by
    simp [OracleComp.support]
  have hle := hbound p (.inl (2, .queryOpen 1 ids)) st res ((congrArg (fun m =>
    res ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0 m)) hrun).mpr hpure)
  have hlen : bound p + 1 ≤ (encList encNat ids).length :=
    (show bound p + 1 = ids.length by simp [ids]) ▸ length_le_length_encList encNat ids
  have hout : (encList encNat ids).length ≤
      ((multiHComPartyPort 3).reply (some (.openedLin 1 ids false))).length := by
    change _ ≤ (encSilentOption (encMultiHComOutput 3) (some (.openedLin 1 ids false))).length
    enc_len [encMultiHComOutput_apply, multiHComOutputEquiv, Equiv.coe_fn_mk]
  change ((multiHComPartyPort 3).reply (some (.openedLin 1 ids false))).length ≤ bound p at hle
  omega

/-! ### Separation from the uncapped target -/

private def bitsPort : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

/-- Stateless adversary that never uses the network and answers a control word `w` by `w ++ w`. -/
private def doublingAdv :
    ExecAdversary 3 (MultiHComInput 3) (MultiHComOutput 3) (MultiHComCompNetQ 3) MultiHComCompNetR
      (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

private theorem doublingAdv_isPPT : doublingAdv.IsPPT (multiHComRealNetPort 3) bitsPort := by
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

private theorem doublingAdv_steady :
    SteadyAdversaryAdmissible (multiHComRealNetPort 3) bitsPort doublingAdv where
  steady := by
    obtain ⟨a⟩ := doublingAdv_isPPT
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

private abbrev CtrlSpec :=
  execSpec 3 (MultiHComInput 3) (MultiHComOutput 3) (List Bool) (List Bool)

/-- Environment that feeds each control reply back as the next control request for `κ + 1`
rounds, starting from a one-bit word. -/
private def feedbackEnv :
    Environment 3 (MultiHComInput 3) (MultiHComOutput 3) (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query (spec := CtrlSpec) (.inr w)) [true]
  pure true

private theorem feedbackEnv_isPPT : feedbackEnv.IsPPT (multiHComPartyPort 3) bitsPort := by
  let iE := WordInterface.exec (multiHComPartyPort 3) bitsPort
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
  rw [feedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

/-- `k` feedback rounds against a machine that doubles every control word need a reply cap of at
least `2 ^ k` times the length of the initial word. -/
private theorem two_pow_mul_le_of_repliesFitOn {ιI : Type} {I : ιI → Type} {iI : WordInterface I}
    {M : Machine I CtrlSpec}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool → ProbOracleComp CtrlSpec Bool) (k : ℕ) (hk : 0 < k) (w : List Bool)
    (s : M.State) (hfit : RepliesFitOn M iI (WordInterface.exec (multiHComPartyPort 3) bitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query (spec := CtrlSpec) (.inr u)) w >>=
        cont) s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := CtrlSpec) (.inr w) >>= _) = prog at hfit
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
    ¬ Computational.AdversaryCap (multiHComPartyPort 3) net bitsPort S C feedbackEnv := by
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
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

/-- Separation (#10521) at `n = 3`, `cap κ = κ + 2`, `C = {0, 1}`: for the
`SteadyAdversaryAdmissible` adversary `doublingAdv`, the uncapped emulation theorem supplies the
simulator `compSim (multiHComSimWord 3 cap) doublingAdv`, and both uncapped profiles admit
`feedbackEnv`. The execution-capped target rejects that simulator with `feedbackEnv`, so
`multiHComExecCutSource` must reject `feedbackEnv` although it accepts `doublingAdv`. -/
private example :
    let cap : ℕ → ℕ := fun κ => κ + 2
    let C : Finset (Fin 3) := {0, 1}
    let S := compSim (multiHComSimWord 3 cap) doublingAdv
    (multiHComExecCutSource 3 bitsPort).Eligible bitsPort doublingAdv ∧
    (multiHComSource 3 bitsPort).Tests (multiHComPartyPort 3) bitsPort doublingAdv C feedbackEnv ∧
    Computational.Witness (multiHComPartyPort 3) bitsPort (multiHComSource 3 bitsPort)
      (multiHComTarget 3 (List Bool) (List Bool))
      (multiHComWordProtocol 3 cap) (fMultiHComWord 3 cap).toProtocol doublingAdv S ∧
    (multiHComTarget 3 (List Bool) (List Bool)).Tests (multiHComPartyPort 3) bitsPort S C
      feedbackEnv ∧
    ¬ (multiHComExecCutTarget 3 cap bitsPort).Tests (multiHComPartyPort 3) bitsPort S C
      feedbackEnv ∧
    ¬ (multiHComExecCutSource 3 bitsPort).Tests (multiHComPartyPort 3) bitsPort doublingAdv C
      feedbackEnv := by
  intro cap C S
  have hcap : ComputableInPolyTime cap encUnary encNat := by realize_ppt
  have hpoly : PolynomiallyBounded cap := by fun_prop
  have hA : (multiHComExecCutSource 3 bitsPort).Eligible bitsPort doublingAdv :=
    ⟨doublingAdv_isPPT, doublingAdv_steady⟩
  have hrej : ¬ (multiHComExecCutTarget 3 cap bitsPort).Tests (multiHComPartyPort 3) bitsPort S C
      feedbackEnv := fun h =>
    not_adversaryCap_feedbackEnv C (fun κ w s => ⟨s, by
      simp only [S, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
      rfl⟩)
      ((Computational.Profile.tests_execCut_iff _ _ _ _ S C feedbackEnv).mp h).2.1
  exact ⟨hA, ⟨feedbackEnv_isPPT, trivial⟩,
    multiHComWitness 3 hcap hpoly bitsPort hA,
    ⟨feedbackEnv_isPPT, trivial⟩, hrej,
    fun h => hrej ((multiHComWord_execCut_admissible_witness_of_implicitBroadcast 3 hcap hpoly
      bitsPort hA).carry C feedbackEnv h)⟩

/-- All three execution-cap theorems hold for an arbitrary (and in particular super-exponential)
capacity schedule `cap : ℕ → ℕ`. -/
private example (cap : ℕ → ℕ) (C : Finset (Fin 3)) :
    Computational.ProtocolCap (multiHComPartyPort 3) (multiHComBackPort 3)
      (fMultiHComWord 3 fun κ => 2 ^ 2 ^ κ).toProtocol
      (dummyAdversary 3 (RoutedNetQ 3 (MultiHComInput 3) (MultiHComBackdoor 3))
        (RoutedNetR (MultiHComOutput 3) (Option (MultiHComOutput 3)))) C
      (fun _ _ => pure true) ∧
    Computational.ExecCap (multiHComPartyPort 3) (multiHComBackPort 3) (multiHComIdealNetPort 3)
      (fMultiHComWord 3 cap).toProtocol
      (dummyAdversary 3 (RoutedNetQ 3 (MultiHComInput 3) (MultiHComBackdoor 3))
        (RoutedNetR (MultiHComOutput 3) (Option (MultiHComOutput 3)))) C
      (fun _ _ => pure true) ∧
    Computational.ExecCap (multiHComPartyPort 3) (multiHComCompNetPort 3) (multiHComRealNetPort 3)
      (multiHComWordProtocol 3 fun κ => 2 ^ 2 ^ κ)
      (dummyAdversary 3 (MultiHComRealQ 3) (MultiHComRealR 3)) C slotPollEnv :=
  have hzero : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (multiHComPartyPort 3) (multiHComIdealNetPort 3)).requestCost
        (pure true) (B (κ, z)) :=
    ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩
  ⟨protocolCap_fMultiHComWord_of_cost 3 (fun κ => 2 ^ 2 ^ κ) C _
      (hasPolyRequestCost_absorbAdversary (multiHComPartyPort 3) (multiHComIdealNetPort 3)
        (multiHComIdealNetPort 3) (steadyAdversaryAdmissible_dummy 3 _).requestCostBounded C _
        hzero),
    execCap_fMultiHComWord_of_cost 3 cap (Adversary.isPPT_dummyAdversary 3 _)
      (steadyAdversaryAdmissible_dummy 3 _).requestCostBounded C _ hzero,
    execCap_multiHComWordProtocol_of_cost 3 (fun κ => 2 ^ 2 ^ κ)
      (Adversary.isPPT_dummyAdversary 3 _)
      (steadyAdversaryAdmissible_dummy 3 _).requestCostBounded C
      slotPollEnv slotPollEnv_cost⟩

end CslibFrontierTests.Crypto.UCMultiHComExecCut

/-!
## Execution-capped emulation of `fMultiHComWord` over bit OT (#1212, #10521)

External checks of `AuthGMWMultiParty.MultiHComWordOfBitOTExecCut` and
`AuthGMWMultiParty.MultiHComSimWord`: boundary coverage at `n = 0`, `n = 1` (`pairCount 1 = 0`),
`n = 2`, and `n = 3`; arbitrary, exponential, and super-exponential capacity schedules (`cap'`,
`2 ^ κ`, `2 ^ 2 ^ κ`) on request-cost and ideal-side execution caps; interactive scaling (`κ + 1`)
emulation and closed `IsPPT encBool` laws at `n = 3`, `C = {0, 1}`; and an echo-doubling adversary
+ feedback environment negative separation against `multiHComExecCutTarget` and
`multiHComWordOfBitOTExecCutSource`.
-/

namespace CslibFrontierTests.Crypto.UCMultiHComWordOfBitOTExecCut

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Encoding Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-- Interactive environment at `n = 3` exercising `multiHComWordProtocolOfBitOT`: honest party `2`
commits its auxiliary bit at slot `κ`, schedules outer `commitData 2 κ`, drives corrupt party `0`'s
commit inside pairwise bit-OT session `0`, and polls `(0, κ)` as party `2`. -/
private def bitOTSlotPollEnv :
    Environment 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComOfBitOTRealQ 3) (MultiHComOfBitOTRealR 3) :=
  fun κ z => do
  let _ ← ProbOracleComp.query
    (spec := execSpec 3 _ _ (MultiHComOfBitOTRealQ 3) (MultiHComOfBitOTRealR 3))
    (.inl ((2 : Fin 3), .commit κ (z.headD false)))
  let _ ← ProbOracleComp.query
    (spec := execSpec 3 _ _ (MultiHComOfBitOTRealQ 3) (MultiHComOfBitOTRealR 3))
    (.inr (.inr (.outer (.commitData 2 κ))))
  let _ ← ProbOracleComp.query
    (spec := execSpec 3 _ _ (MultiHComOfBitOTRealQ 3) (MultiHComOfBitOTRealR 3))
    (.inr (.inr (.sub (0 : Fin 3) (.inl ((0 : Fin 3), .commit κ true)))))
  let o ← ProbOracleComp.query
    (spec := execSpec 3 _ _ (MultiHComOfBitOTRealQ 3) (MultiHComOfBitOTRealR 3))
    (.inl ((2 : Fin 3), .queryCommit 0 κ))
  pure (o.isSome || z.headD false)

private theorem computable_bitOT_commitData {γ : Type} {enc : γ ↪ List Bool} {id : γ → ℕ}
    (hid : ComputableInPolyTime id enc encNat) :
    ComputableInPolyTime (fun a =>
      (multiHComOfBitOTRealNetPort 3).query (.inr (.outer (.commitData 2 (id a))))) enc encBits :=
  (ComputableInPolyTime.bitsAppend (.const [true, false, false])
    ((ComputableInPolyTime.const (2 : Fin 3)).prod hid).encoding_comp).of_enc_eq fun _ => rfl

private theorem computable_bitOT_subCommit {γ : Type} {enc : γ ↪ List Bool} {id : γ → ℕ}
    (hid : ComputableInPolyTime id enc encNat) :
    ComputableInPolyTime (fun a => (multiHComOfBitOTRealNetPort 3).query
      (.inr (.sub (0 : Fin 3) (.inl ((0 : Fin 3), .commit (id a) true))))) enc encBits := by
  have hx : ComputableInPolyTime (fun a => HComInput.commit (id a) true) enc encHComInput :=
    (ComputableInPolyTime.bitsCons (.const false) (hid.prod (.const true)).encoding_comp).of_enc_eq
      fun _ => rfl
  have hs : ComputableInPolyTime
      (fun a => (multiHComOfBitOTSubNetPort 3).query (.inl ((0 : Fin 3), .commit (id a) true)))
      enc encBits :=
    (ComputableInPolyTime.bitsCons (.const false)
      ((ComputableInPolyTime.const (encOut := encFinEnum (Fin 3)) (0 : Fin 3)).prod
        hx).encoding_comp).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.bitsAppend (.const [true, true])
    ((ComputableInPolyTime.const (encOut := encFinEnum (Fin 3)) (0 : Fin 3)).prod
      hs).encoding_comp).of_enc_eq fun _ => rfl

private theorem bitOTSlotPollEnv_isPPT :
    bitOTSlotPollEnv.IsPPT (multiHComPartyPort 3) (multiHComOfBitOTRealNetPort 3) := by
  let iE := WordInterface.exec (multiHComPartyPort 3) (multiHComOfBitOTRealNetPort 3)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hid : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encNat := by
    realize_ppt
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (UCMultiHComExecCut.computable_party_query (computable_multiHComInput_commit hid hb) 2) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (computable_bitOT_commitData hid) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (computable_bitOT_subCommit hid) hlim
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (UCMultiHComExecCut.computable_party_query
      (computable_multiHComInput_queryCommit (.const 0) hid) 2) hlim
  have _ := (multiHComPartyPort 3).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((multiHComPartyPort 3).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.seq (hq₄.bind_with
    (second := fun e u => pure (((multiHComPartyPort 3).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn)))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [bitOTSlotPollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem bitOTSlotPollEnv_cost :
    HasPolyRequestCost (multiHComPartyPort 3) (multiHComOfBitOTRealNetPort 3) bitOTSlotPollEnv := by
  have hid : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) (encProd encUnary encBits)
      encNat := by realize_ppt
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
      (encProd encUnary encBits) encBool := by realize_ppt
  have _ := UCMultiHComExecCut.computable_party_query (computable_multiHComInput_commit hid hb) 2
  have _ := computable_bitOT_commitData hid
  have _ := computable_bitOT_subCommit hid
  have _ := UCMultiHComExecCut.computable_party_query
    (computable_multiHComInput_queryCommit (.const 0) hid) 2
  refine ⟨fun p =>
      ((multiHComPartyPort 3).query ((2 : Fin 3), .commit p.1 (p.2.headD false))).length + 1 +
      (((multiHComOfBitOTRealNetPort 3).query (.inr (.outer (.commitData 2 p.1)))).length + 1 +
      (((multiHComOfBitOTRealNetPort 3).query
        (.inr (.sub (0 : Fin 3) (.inl ((0 : Fin 3), .commit p.1 true))))).length + 1 +
      (((multiHComPartyPort 3).query ((2 : Fin 3), .queryCommit 0 p.1)).length + 1 + 0))),
    by realize_ppt, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

private theorem pureEnv_isPPT {n : ℕ} [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Environment.IsPPT (n := n) (In := MultiHComInput n) (Out := MultiHComOutput n)
      (fun _ _ => pure true) (multiHComPartyPort n) control :=
  (ComputableInPolyTime.const true).isOraclePPTOn.congr fun _ _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl

private theorem pureEnv_cost {n : ℕ} [NeZero n] {Q R : Type} (control : WordPort Q R) :
    HasPolyRequestCost (n := n) (In := MultiHComInput n) (Out := MultiHComOutput n)
      (multiHComPartyPort n) control (fun _ _ => pure true) :=
  ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩

/-- Boundary check across `n = 0`, `n = 1` (`pairCount 1 = 0`, i.e., `m = 0` pairwise bit-OT
sessions), `n = 2` (`pairCount 2 = 1`), and `n = 3` with scaling capacity `cap κ = κ + 1`: pointwise
zero-error equality at `n = 0, 1` (`C = ∅`); `Profile.execCut` emulation over an arbitrary control
port at `n = 1, 2, 3`; and closed `IsPPT encBool` ideal/real execution laws at `n = 1`
(`C = Finset.univ`) and `n = 2` (`C = {0}`). -/
private example {Q R : Type} (control : WordPort Q R)
    (Z₀ : Environment 0 (MultiHComInput 0) (MultiHComOutput 0)
      (MultiHComOfBitOTRealQ 0) (MultiHComOfBitOTRealR 0))
    (κ : ℕ) (z : List Bool) :
    let cap : ℕ → ℕ := fun κ => κ + 1
    let D₁ := dummyAdversary 1 (MultiHComOfBitOTRealQ 1) (MultiHComOfBitOTRealR 1)
    let D₂ := dummyAdversary 2 (MultiHComOfBitOTRealQ 2) (MultiHComOfBitOTRealR 2)
    let Z₁ : Environment 1 (MultiHComInput 1) (MultiHComOutput 1)
        (MultiHComOfBitOTRealQ 1) (MultiHComOfBitOTRealR 1) := fun _ _ => pure true
    let Z₂ : Environment 2 (MultiHComInput 2) (MultiHComOutput 2)
        (MultiHComOfBitOTRealQ 2) (MultiHComOfBitOTRealR 2) := fun _ _ => pure true
    pairCount 0 = 0 ∧ pairCount 1 = 0 ∧ pairCount 2 = 1 ∧
    (exec (multiHComWordProtocolOfBitOT 0 cap) (dummyAdversary 0 _ _) ∅ Z₀ κ z).eval =
      (exec (fMultiHComWord 0 cap).toProtocol (multiHComSimWordOfBitOT 0 cap) ∅ Z₀ κ z).eval ∧
    (exec (multiHComWordProtocolOfBitOT 1 cap) D₁ ∅ Z₁ κ z).eval =
      (exec (fMultiHComWord 1 cap).toProtocol (multiHComSimWordOfBitOT 1 cap) ∅ Z₁ κ z).eval ∧
    Computational.EmulatesOn (multiHComPartyPort 1) control
      (multiHComWordOfBitOTExecCutSource 1 control) (multiHComExecCutTarget 1 cap control)
      (multiHComWordProtocolOfBitOT 1 cap) (fMultiHComWord 1 cap).toProtocol ∧
    Computational.EmulatesOn (multiHComPartyPort 2) control
      (multiHComWordOfBitOTExecCutSource 2 control) (multiHComExecCutTarget 2 cap control)
      (multiHComWordProtocolOfBitOT 2 cap) (fMultiHComWord 2 cap).toProtocol ∧
    Computational.EmulatesOn (multiHComPartyPort 3) control
      (multiHComWordOfBitOTExecCutSource 3 control) (multiHComExecCutTarget 3 cap control)
      (multiHComWordProtocolOfBitOT 3 cap) (fMultiHComWord 3 cap).toProtocol ∧
    IsPPT encBool (fun κ z => exec (fMultiHComWord 1 cap).toProtocol
      (compSim (multiHComSimWordOfBitOT 1 cap) D₁) Finset.univ Z₁ κ z) ∧
    IsPPT encBool (fun κ z => exec (multiHComWordProtocolOfBitOT 1 cap) D₁ Finset.univ Z₁ κ z) ∧
    IsPPT encBool (fun κ z => exec (fMultiHComWord 2 cap).toProtocol
      (compSim (multiHComSimWordOfBitOT 2 cap) D₂) {0} Z₂ κ z) ∧
    IsPPT encBool (fun κ z => exec (multiHComWordProtocolOfBitOT 2 cap) D₂ {0} Z₂ κ z) := by
  intro cap D₁ D₂ Z₁ Z₂
  have hcap : ComputableInPolyTime cap encUnary encUnary := by realize_ppt [cap]
  have hD₁ := multiHComWordOfBitOTSource_eligible_dummy 1
  have hD₂ := multiHComWordOfBitOTSource_eligible_dummy 2
  have hZ₁ : (multiHComWordOfBitOTExecCutSource 1 (multiHComOfBitOTRealNetPort 1)).Tests
      (multiHComPartyPort 1) (multiHComOfBitOTRealNetPort 1) D₁ Finset.univ Z₁ :=
    ⟨pureEnv_isPPT _, pureEnv_cost _⟩
  have hZ₂ : (multiHComWordOfBitOTExecCutSource 2 (multiHComOfBitOTRealNetPort 2)).Tests
      (multiHComPartyPort 2) (multiHComOfBitOTRealNetPort 2) D₂ {0} Z₂ :=
    ⟨pureEnv_isPPT _, pureEnv_cost _⟩
  exact ⟨by decide, by decide, by decide,
    eval_exec_multiHComWordOfBitOT_dummy_eq cap (fun i => i.elim0) Z₀ κ z,
    eval_exec_multiHComWordOfBitOT_dummy_eq cap (fun _ _ => by simp) Z₁ κ z,
    multiHComWordOfBitOT_emulatesOn_execCut_admissible_of_implicitBroadcast 1 hcap control,
    multiHComWordOfBitOT_emulatesOn_execCut_admissible_of_implicitBroadcast 2 hcap control,
    multiHComWordOfBitOT_emulatesOn_execCut_admissible_of_implicitBroadcast 3 hcap control,
    isPPT_ideal_exec_multiHComWordOfBitOT_execCut 1 hcap _ hD₁ Finset.univ hZ₁,
    isPPT_real_exec_multiHComWordOfBitOT_execCut 1 hcap _ hD₁ Finset.univ hZ₁,
    isPPT_ideal_exec_multiHComWordOfBitOT_execCut 2 hcap _ hD₂ {0} hZ₂,
    isPPT_real_exec_multiHComWordOfBitOT_execCut 2 hcap _ hD₂ {0} hZ₂⟩

/-- Positive interactive run at `n = 3`, scaling capacity `cap κ = κ + 1`, dishonest majority
`C = {0, 1}`: `dummyAdversary` and `bitOTSlotPollEnv` pass `multiHComWordOfBitOTExecCutSource`,
both `multiHComSimWordOfBitOT` and its `compSim` lift satisfy `multiHComExecCutTarget`, all three
untruncated executions have uniform strict-PPT output laws, and the sampled advantage under `1 ^ κ`
is negligible and satisfies the sharp pointwise bound. -/
private example :
    let cap : ℕ → ℕ := fun κ => κ + 1
    let D := dummyAdversary 3 (MultiHComOfBitOTRealQ 3) (MultiHComOfBitOTRealR 3)
    let C : Finset (Fin 3) := {0, 1}
    let port := multiHComOfBitOTRealNetPort 3
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (multiHComWordOfBitOTExecCutSource 3 port).Eligible port D ∧
    (multiHComWordOfBitOTExecCutSource 3 port).Tests (multiHComPartyPort 3) port D C
      bitOTSlotPollEnv ∧
    (multiHComExecCutTarget 3 cap port).Tests (multiHComPartyPort 3) port
      (multiHComSimWordOfBitOT 3 cap) C bitOTSlotPollEnv ∧
    (multiHComExecCutTarget 3 cap port).Tests (multiHComPartyPort 3) port
      (compSim (multiHComSimWordOfBitOT 3 cap) D) C bitOTSlotPollEnv ∧
    IsPPT encBool (fun κ z => exec (fMultiHComWord 3 cap).toProtocol
      (multiHComSimWordOfBitOT 3 cap) C bitOTSlotPollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (fMultiHComWord 3 cap).toProtocol
      (compSim (multiHComSimWordOfBitOT 3 cap) D) C bitOTSlotPollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (multiHComWordProtocolOfBitOT 3 cap) D C
      bitOTSlotPollEnv κ z) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (multiHComWordProtocolOfBitOT 3 cap) D C bitOTSlotPollEnv)
        draw κ)
      (Computational.sampled (exec (fMultiHComWord 3 cap).toProtocol
        (multiHComSimWordOfBitOT 3 cap) C bitOTSlotPollEnv) draw κ)) ∧
    ∀ κ, advantage (multiHComWordProtocolOfBitOT 3 cap) (fMultiHComWord 3 cap).toProtocol D
      (compSim (multiHComSimWordOfBitOT 3 cap) D) C bitOTSlotPollEnv κ (encUnary κ) ≤
        multiHComErr 3 cap C κ +
          ((C.card * (3 - C.card) * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) *
            (2 : ℝ≥0)⁻¹ ^ κ := by
  intro cap D C port draw
  have hcap : ComputableInPolyTime cap encUnary encUnary := by realize_ppt [cap]
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  have hD : (multiHComWordOfBitOTExecCutSource 3 port).Eligible port D :=
    multiHComWordOfBitOTSource_eligible_dummy 3
  have hZ : (multiHComWordOfBitOTExecCutSource 3 port).Tests (multiHComPartyPort 3) port D C
      bitOTSlotPollEnv :=
    ⟨bitOTSlotPollEnv_isPPT, bitOTSlotPollEnv_cost⟩
  have hdummy := multiHComWordOfBitOT_execCut_dummy_witness_of_implicitBroadcast 3 hcap
  have hadm := multiHComWordOfBitOT_execCut_admissible_witness_of_implicitBroadcast 3 hcap port hD
  refine ⟨hD, hZ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hdummy.carry C bitOTSlotPollEnv hZ
  · exact hadm.carry C bitOTSlotPollEnv hZ
  · exact hdummy.isPPT_ideal_exec rfl (fun h => h.2)
      (WordPort.computable_partyIndex (multiHComIn 3))
      (fMultiHComWord_isPPT 3 (ComputableInPolyTime.unary_to_binary.comp hcap)).toProtocol hZ
  · exact isPPT_ideal_exec_multiHComWordOfBitOT_execCut 3 hcap port hD C hZ
  · exact isPPT_real_exec_multiHComWordOfBitOT_execCut 3 hcap port hD C hZ
  · dsimp only [D]
    exact hdummy.close C bitOTSlotPollEnv hZ draw hdraw
  · exact fun κ => advantage_multiHComWordOfBitOT_compSim_le cap D C bitOTSlotPollEnv κ
      (encUnary κ)

/-- Arbitrary/unconstrained (`cap' : ℕ → ℕ`), exponential (`2 ^ κ`), and super-exponential
(`2 ^ 2 ^ κ`) capacity checks: `adversaryRequestCostBounded_multiHComSimWord` and
`adversaryRequestCostBounded_multiHComSimWordOfBitOT` require no assumption on `cap` (accepting
arbitrary `cap' : ℕ → ℕ` and `2 ^ κ` at `n = 1` and `n = 3`), `execCap_fMultiHComWord_of_cost`
accepts both `2 ^ κ` and `2 ^ 2 ^ κ` without any assumption on `cap`, and
`execCap_multiHComWordProtocolOfBitOT_of_cost` holds for scaling `cap κ = κ + 1` against
`bitOTSlotPollEnv`. -/
private example (cap' : ℕ → ℕ) (C : Finset (Fin 3)) :
    AdversaryRequestCostBounded (multiHComIdealNetPort 1) (multiHComRealNetPort 1)
      (multiHComSimWord 1 cap') ∧
    AdversaryRequestCostBounded (multiHComIdealNetPort 3) (multiHComRealNetPort 3)
      (multiHComSimWord 3 fun κ => 2 ^ κ) ∧
    AdversaryRequestCostBounded (multiHComIdealNetPort 1) (multiHComOfBitOTRealNetPort 1)
      (multiHComSimWordOfBitOT 1 cap') ∧
    AdversaryRequestCostBounded (multiHComIdealNetPort 3) (multiHComOfBitOTRealNetPort 3)
      (multiHComSimWordOfBitOT 3 cap') ∧
    AdversaryRequestCostBounded (multiHComIdealNetPort 3) (multiHComOfBitOTRealNetPort 3)
      (multiHComSimWordOfBitOT 3 fun κ => 2 ^ κ) ∧
    Computational.ExecCap (multiHComPartyPort 3) (multiHComBackPort 3) (multiHComRealNetPort 3)
      (fMultiHComWord 3 fun κ => 2 ^ κ).toProtocol (multiHComSimWord 3 fun κ => 2 ^ κ) C
      (fun _ _ => pure true) ∧
    Computational.ExecCap (multiHComPartyPort 3) (multiHComBackPort 3) (multiHComIdealNetPort 3)
      (fMultiHComWord 3 fun κ => 2 ^ 2 ^ κ).toProtocol
      (dummyAdversary 3 (RoutedNetQ 3 (MultiHComInput 3) (MultiHComBackdoor 3))
        (RoutedNetR (MultiHComOutput 3) (Option (MultiHComOutput 3)))) C
      (fun _ _ => pure true) ∧
    Computational.ExecCap (multiHComPartyPort 3) (multiHComOfBitOTCompNetPort 3)
      (multiHComOfBitOTRealNetPort 3) (multiHComWordProtocolOfBitOT 3 fun κ => κ + 1)
      (dummyAdversary 3 (MultiHComOfBitOTRealQ 3) (MultiHComOfBitOTRealR 3)) C
      bitOTSlotPollEnv := by
  have hpow : ComputableInPolyTime (fun κ : ℕ => 2 ^ κ) encUnary encNat :=
    ComputableInPolyTime.binary_two_pow
  have hcap : ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary := by realize_ppt
  exact ⟨adversaryRequestCostBounded_multiHComSimWord 1 cap',
    adversaryRequestCostBounded_multiHComSimWord 3 (fun κ => 2 ^ κ),
    adversaryRequestCostBounded_multiHComSimWordOfBitOT 1 cap',
    adversaryRequestCostBounded_multiHComSimWordOfBitOT 3 cap',
    adversaryRequestCostBounded_multiHComSimWordOfBitOT 3 (fun κ => 2 ^ κ),
    execCap_fMultiHComWord_of_cost 3 (fun κ => 2 ^ κ) (multiHComSimWord_isPPT 3 hpow)
      (adversaryRequestCostBounded_multiHComSimWord 3 _) C _ (pureEnv_cost _),
    execCap_fMultiHComWord_of_cost 3 (fun κ => 2 ^ 2 ^ κ) (Adversary.isPPT_dummyAdversary 3 _)
      (steadyAdversaryAdmissible_dummy 3 _).requestCostBounded C _ (pureEnv_cost _),
    execCap_multiHComWordProtocolOfBitOT_of_cost 3 hcap (Adversary.isPPT_dummyAdversary 3 _)
      (steadyAdversaryAdmissible_dummy 3 _).requestCostBounded C bitOTSlotPollEnv
      bitOTSlotPollEnv_cost⟩

/-! ### Negative echo-doubling separation over `multiHComWordProtocolOfBitOT` -/

/-- Stateless echo-doubling adversary over `multiHComOfBitOTRealNetPort 3` and `bitsPort`:
answers every control word `w` by `w ++ w` without touching the network. -/
private def doublingAdvOfBitOT :
    ExecAdversary 3 (MultiHComInput 3) (MultiHComOutput 3)
      (MultiHComOfBitOTCompNetQ 3) MultiHComOfBitOTCompNetR (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

private theorem doublingAdvOfBitOT_isPPT :
    doublingAdvOfBitOT.IsPPT (multiHComOfBitOTRealNetPort 3) UCMultiHComExecCut.bitsPort := by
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

private theorem doublingAdvOfBitOT_steady :
    SteadyAdversaryAdmissible (multiHComOfBitOTRealNetPort 3) UCMultiHComExecCut.bitsPort
      doublingAdvOfBitOT where
  steady := by
    obtain ⟨a⟩ := doublingAdvOfBitOT_isPPT
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Single-query control environment sending `[true]` once on `bitsPort` (positive contrast to
`feedbackEnv`). -/
private def oneCtrlEnv :
    Environment 3 (MultiHComInput 3) (MultiHComOutput 3) (List Bool) (List Bool) := fun _ _ => do
  let w ← ProbOracleComp.query
    (spec := execSpec 3 (MultiHComInput 3) (MultiHComOutput 3) (List Bool) (List Bool))
    (.inr [true])
  pure (w.headD false)

private theorem oneCtrlEnv_isPPT :
    oneCtrlEnv.IsPPT (multiHComPartyPort 3) UCMultiHComExecCut.bitsPort := by
  let iE := WordInterface.exec (multiHComPartyPort 3) UCMultiHComExecCut.bitsPort
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hq := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (ComputableInPolyTime.const ([true] : List Bool)) hlim
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool => p.2.headD false)
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  exact (hq.bind_with (second := fun _ u => pure (u.headD false)) hfin.isOraclePPTOn).congr
    fun _ _ o t => by
      apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
      simp only [oneCtrlEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
        UCMultiHComExecCut.bitsPort, Sum.map_inr, Sum.elim_inr]
      rfl

private theorem oneCtrlEnv_cost :
    HasPolyRequestCost (multiHComPartyPort 3) UCMultiHComExecCut.bitsPort oneCtrlEnv :=
  ⟨fun _ => 2, .const 2, fun _ _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Negative separation (#10521) at `n = 3`, `cap κ = κ + 1`, `C = {0, 1}` over `bitsPort`:
`doublingAdvOfBitOT` is `SteadyAdversaryAdmissible` and passes `multiHComWordOfBitOTExecCutSource`
with the 1-query environment `oneCtrlEnv` (yielding closed `IsPPT encBool` laws). Against
`feedbackEnv`, however, uncapped `multiHComWordOfBitOTSource` and `multiHComTarget` admit both the
adversary and `S := compSim (multiHComSimWordOfBitOT 3 cap) doublingAdvOfBitOT`, whereas
`Profile.execCut` rejects both (`¬ AdversaryCap` for both `doublingAdvOfBitOT` and `S`),
`feedbackEnv` violates `HasPolyRequestCost` (and `multiHComWordOfBitOTExecCutSource.Tests`), and
no `Computational.Witness` exists from uncapped `multiHComWordOfBitOTSource` to
`multiHComExecCutTarget` for `(doublingAdvOfBitOT, S)`. -/
private example :
    let cap : ℕ → ℕ := fun κ => κ + 1
    let C : Finset (Fin 3) := {0, 1}
    let bp := UCMultiHComExecCut.bitsPort
    let fb := UCMultiHComExecCut.feedbackEnv
    let S := compSim (multiHComSimWordOfBitOT 3 cap) doublingAdvOfBitOT
    (multiHComWordOfBitOTExecCutSource 3 bp).Eligible bp doublingAdvOfBitOT ∧
    IsPPT encBool (fun κ z => exec (fMultiHComWord 3 cap).toProtocol S C oneCtrlEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (multiHComWordProtocolOfBitOT 3 cap) doublingAdvOfBitOT C
      oneCtrlEnv κ z) ∧
    (multiHComWordOfBitOTSource 3 bp).Tests (multiHComPartyPort 3) bp doublingAdvOfBitOT C fb ∧
    Computational.Witness (multiHComPartyPort 3) bp (multiHComWordOfBitOTSource 3 bp)
      (multiHComTarget 3 (List Bool) (List Bool))
      (multiHComWordProtocolOfBitOT 3 cap) (fMultiHComWord 3 cap).toProtocol
      doublingAdvOfBitOT S ∧
    (multiHComTarget 3 (List Bool) (List Bool)).Tests (multiHComPartyPort 3) bp S C fb ∧
    ¬ Computational.AdversaryCap (multiHComPartyPort 3) (multiHComOfBitOTRealNetPort 3) bp
      doublingAdvOfBitOT C fb ∧
    ¬ Computational.AdversaryCap (multiHComPartyPort 3) (multiHComIdealNetPort 3) bp S C fb ∧
    ¬ (multiHComExecCutTarget 3 cap bp).Tests (multiHComPartyPort 3) bp S C fb ∧
    ¬ HasPolyRequestCost (multiHComPartyPort 3) bp fb ∧
    ¬ (multiHComWordOfBitOTExecCutSource 3 bp).Tests (multiHComPartyPort 3) bp
      doublingAdvOfBitOT C fb ∧
    ¬ Nonempty (Computational.Witness (multiHComPartyPort 3) bp (multiHComWordOfBitOTSource 3 bp)
      (multiHComExecCutTarget 3 cap bp)
      (multiHComWordProtocolOfBitOT 3 cap) (fMultiHComWord 3 cap).toProtocol
      doublingAdvOfBitOT S) := by
  intro cap C bp fb S
  have hcap : ComputableInPolyTime cap encUnary encUnary := by realize_ppt [cap]
  have hA : (multiHComWordOfBitOTExecCutSource 3 bp).Eligible bp doublingAdvOfBitOT :=
    ⟨doublingAdvOfBitOT_isPPT, doublingAdvOfBitOT_steady⟩
  have hOne : (multiHComWordOfBitOTExecCutSource 3 bp).Tests (multiHComPartyPort 3) bp
      doublingAdvOfBitOT C oneCtrlEnv := ⟨oneCtrlEnv_isPPT, oneCtrlEnv_cost⟩
  have hNoRealCap : ¬ Computational.AdversaryCap (multiHComPartyPort 3)
      (multiHComOfBitOTRealNetPort 3) bp doublingAdvOfBitOT C fb :=
    UCMultiHComExecCut.not_adversaryCap_feedbackEnv C fun _ _ s => ⟨s, rfl⟩
  have hNoSimCap : ¬ Computational.AdversaryCap (multiHComPartyPort 3)
      (multiHComIdealNetPort 3) bp S C fb :=
    UCMultiHComExecCut.not_adversaryCap_feedbackEnv C fun _ _ s => ⟨s, by
      simp only [S, compSim, Machine.comp, doublingAdvOfBitOT, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩
  have hNoTarget : ¬ (multiHComExecCutTarget 3 cap bp).Tests (multiHComPartyPort 3) bp S C fb :=
    fun h => hNoSimCap ((Computational.Profile.tests_execCut_iff _ _ _ _ S C fb).mp h).2.1
  have hNoCost : ¬ HasPolyRequestCost (multiHComPartyPort 3) bp fb := fun hc =>
    hNoRealCap ((doublingAdvOfBitOT_isPPT.liftAdversary
      (party := multiHComPartyPort 3)).replyCapOn_of_cost C fb hc)
  exact ⟨hA,
    isPPT_ideal_exec_multiHComWordOfBitOT_execCut 3 hcap bp hA C hOne,
    isPPT_real_exec_multiHComWordOfBitOT_execCut 3 hcap bp hA C hOne,
    ⟨UCMultiHComExecCut.feedbackEnv_isPPT, trivial⟩,
    multiHComWordOfBitOT_admissibleWitness_of_implicitBroadcast 3 hcap bp hA,
    ⟨UCMultiHComExecCut.feedbackEnv_isPPT, trivial⟩,
    hNoRealCap, hNoSimCap, hNoTarget, hNoCost, fun h => hNoCost h.2,
    fun ⟨w⟩ => hNoTarget (w.carry C fb ⟨UCMultiHComExecCut.feedbackEnv_isPPT, trivial⟩)⟩

end CslibFrontierTests.Crypto.UCMultiHComWordOfBitOTExecCut

namespace CslibFrontierTests.Crypto.UCAuthGMWWordOfBC

/-! ### Explicit-broadcast authenticated-GMW protocol (`authGMWWordProtocolOfBC`)

Exercises `AuthGMWWordOfBC` at `n = 0, 1, 2, 3` with `bcCap κ = κ + 1`: slot layout and
`advantage_composeHetFamily_singleSlot_le` compatibility, broadcast-key indexing and local-view
laws, `agreedBit` and `ViewsAgree` (including a negative witness), handler rejection and
`startOpen`/`sendOpen` isolation, end-to-end `UC.exec` broadcast delivery with a pre-`recv`
negative isolation witness and separation from shared-transcript `authGMWWordProtocol`, and
non-vacuous strict-PPT, `PolyBounded`, codec, and `PolyTime` witnesses. -/

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Turing.MultiTapeTM AuthGMWBroadcast
open MultiBroadcast (BroadcastInv)

private abbrev bcCap : ℕ → ℕ := fun κ => κ + 1

private theorem bcCap_polyTime : ComputableInPolyTime bcCap encUnary encNat := by
  realize_ppt [bcCap]

/-- Slot layout of `authGMWBCSubFamily`: `fMultiBCWord` at `0`, `fMultiHComWord` at `1`, and
pairwise-embedded `fHComMulWord` at `e.succ.succ`. -/
example :
    authGMWBCSubFamily 3 bcCap 0 =
        (fMultiBCWord 3 (authGMWBCCap 3 bcCap) multiBCBitMsgCap).toProtocol ∧
      authGMWBCSubFamily 3 bcCap (0 : Fin (pairCount 3 + 1)).succ =
        (fMultiHComWord 3 (authGMWMultiCap 3 bcCap)).toProtocol ∧
      ∀ e : Fin (pairCount 3),
        authGMWBCSubFamily 3 bcCap e.succ.succ =
          (fHComMulWord (authGMWPairCap bcCap)).toProtocol.embedPair
            (pair0 e) (pair1 e) (pair0_ne_pair1 e) :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- Slot `0` of `authGMWWordProtocolOfBC 3 bcCap` plugs directly into
`advantage_composeHetFamily_singleSlot_le` with no index re-packing. -/
example {NQ₀ NR₀ : Type}
    (π₀ : Protocol 3 (MultiBCInput 3) (BroadcastOutput (List Bool)) NQ₀ NR₀)
    (S₀ : Adversary 3 (RoutedNetQ 3 (MultiBCInput 3) NQ₀)
      (RoutedNetR (BroadcastOutput (List Bool)) NR₀)
      (RoutedNetQ 3 (MultiBCInput 3) (MultiBCBackQ 3))
      (RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR 3 (List Bool))))
    (C : Finset (Fin 3))
    (Z : Environment 3 (AuthGMWInput 3) AuthGMWOutput
      (RoutedNetQ 3 (AuthGMWInput 3) (HetMultiNetQ (pairCount 3 + 2) (AuthGMWBCNetQ 3) fun j =>
        RoutedNetQ 3 (AuthGMWBCSubIn 3 j)
          (Fin.cases (motive := fun _ => Type) NQ₀ (AuthGMWSubBackQ 3) j)))
      (RoutedNetR AuthGMWOutput (AuthGMWNetR ⊕ ((i : Fin (pairCount 3 + 2)) ×
        RoutedNetR (AuthGMWBCSubOut 3 i)
          (Fin.cases (motive := fun _ => Type) NR₀ (AuthGMWSubBackR 3) i)))))
    (κ : ℕ) (z : List Bool) :
    let π := singleSlotProto (SubIn := AuthGMWBCSubIn 3) (SubOut := AuthGMWBCSubOut 3)
      π₀ (authGMWSubFamilyWord 3 bcCap)
    let φ₀ := (fMultiBCWord 3 (authGMWBCCap 3 bcCap) multiBCBitMsgCap).toProtocol
    let Sfam := singleSlotSimFamily (TailNQ := AuthGMWSubBackQ 3) (TailNR := AuthGMWSubBackR 3) S₀
    advantage (composeHetFamily (authGMWHybridWordOfBC 3 bcCap) π)
        (authGMWWordProtocolOfBC 3 bcCap) (dummyAdversary 3 _ _)
        (singleSlotSim (AuthGMWInput 3) AuthGMWOutput (AuthGMWBCNetQ 3) AuthGMWNetR S₀) C Z κ z ≤
      advantage π₀ φ₀ (dummyAdversary 3 _ _) S₀ C
        (hetSessionHopEnv C (authGMWHybridWordOfBC 3 bcCap) π
          (authGMWBCSubFamily 3 bcCap) Sfam Z 0) κ z :=
  advantage_composeHetFamily_singleSlot_le (authGMWHybridWordOfBC 3 bcCap) π₀ _
    (authGMWSubFamilyWord 3 bcCap) S₀ C Z κ z

/-! #### Broadcast keys, caps, spoofing, and local views -/

private def sk3 : AuthGMWSyncKey 3 := ⟨0, 2, .share, 1, 1⟩
private def sk3Sac : AuthGMWSyncKey 3 := ⟨0, 2, .sacMask 1, 1, 0⟩

private def bcKeys3 : List (AuthGMWBCKey 3) :=
  [.syncChallenge sk3, .syncResponse sk3, .syncChallenge sk3Sac,
    .openReady 2 1 0, .openReady 2 1 2]

private def bcPoll (s : MultiBCState 3) (key : AuthGMWBCKey 3) (i : Fin 3) : Option Bool :=
  multiBCReadBit (s.onInput i (key.bcSid 1, .poll)).1

private def bcSend (C : Finset (Fin 3)) (p : Fin 3) (key : AuthGMWBCKey 3) (b : Bool)
    (q : BroadcastBackQ 3 (List Bool)) (i : Fin 3) : MultiBCState 3 :=
  let s := (MultiBCState.init (authGMWBCCap 3 bcCap 1) (multiBCBitMsgCap 1) C).onInput p
    (key.bcSid 1, .broadcast [b])
  let s := s.2.onBackdoor (key.bcSid 1, q)
  (s.2.onBackdoor (key.bcSid 1, .deliver i)).2

private def bcLatch (key : AuthGMWBCKey 3) (b : Bool) : BroadcastBackQ 3 (List Bool) :=
  if key.sender = 2 then .finalize else .corruptBroadcast (some [b])

/-- Distinct in-range `bcSid` values across all three phases (including `sacMask` and `openReady`
with `i ≠ r` and `i = r`) at `n = 3, κ = 1`, and at `n = 2, κ = 0`. -/
example :
    (bcKeys3.map fun key => (key.index 1, key.sender)).Nodup ∧
      bcKeys3.all (fun key => key.valid 1 (bcCap 1) &&
        decide (key.index 1 < authGMWBCCap 3 bcCap 1)) = true ∧
      (let sk : AuthGMWSyncKey 2 := ⟨0, 1, .share, 0, 0⟩
       let ks : List (AuthGMWBCKey 2) :=
         [.syncChallenge sk, .syncResponse sk, .openReady 0 0 1, .openReady 1 0 1]
       (ks.map fun k => (k.index 0, k.sender)).Nodup ∧
         ks.all (fun k => k.valid 0 (bcCap 0) &&
           decide (k.index 0 < authGMWBCCap 2 bcCap 0)) = true) := by
  decide

/-- Injectivity on `inBounds` keys (without requiring `valid` or a wire cap) and polynomial growth
of `authGMWBCCap`. -/
example :
    (∀ {n κ : ℕ} {k₁ k₂ : AuthGMWBCKey n}, k₁.inBounds κ → k₂.inBounds κ → k₁ ≠ k₂ →
      k₁.bcSid κ ≠ k₂.bcSid κ) ∧
      PolynomiallyBounded (authGMWBCCap 3 bcCap) :=
  ⟨fun h₁ h₂ hne h => hne (AuthGMWBCKey.bcSid_injOn h₁ h₂ h),
    authGMWBCCap_polynomiallyBounded 3 (PolynomiallyBounded.id.add (.const 1))⟩

/-- Out-of-range wire `w = bcCap 1 = 2` is rejected by both `valid` and the slot-`0` session cap in
all three phases; out-of-range `round`, out-of-range `sacMask`, and `sender = verifier` are
rejected by `valid`. -/
example :
    let badWire : List (AuthGMWBCKey 3) :=
      [.syncChallenge ⟨0, 2, .share, 2, 0⟩, .syncResponse ⟨0, 2, .share, 2, 0⟩, .openReady 2 2 0]
    badWire.all (fun key => !key.valid 1 (bcCap 1) &&
        decide (¬ key.index 1 < authGMWBCCap 3 bcCap 1) &&
        decide (bcPoll (bcSend {0, 1} key.sender key true (bcLatch key true) 1) key 1 = none))
        = true ∧
      (AuthGMWBCKey.syncChallenge (⟨0, 2, .share, 0, 2⟩ : AuthGMWSyncKey 3)).valid 1 2 = false ∧
      (AuthGMWBCKey.syncChallenge (⟨0, 2, .sacMask 2, 0, 0⟩ : AuthGMWSyncKey 3)).valid 1 2 = false ∧
      (AuthGMWBCKey.syncResponse (⟨2, 2, .share, 0, 0⟩ : AuthGMWSyncKey 3)).valid 1 2 = false := by
  decide

/-- Delivery across all three phases under dishonest majority `C = {0, 1}` (honest `2`, corrupt
`0`), with no cross-key leakage, no delivery to an undelivered party, and spoofing rejected. -/
example :
    bcKeys3.all (fun key => [false, true].all fun b =>
      let s := bcSend {0, 1} key.sender key b (bcLatch key b) 1
      decide (bcPoll s key 1 = some b) && decide (bcPoll s key 2 = none) &&
        bcKeys3.all fun key' => decide (key' = key ∨ bcPoll s key' 1 = none)) = true ∧
    bcKeys3.all (fun key => ([0, 1, 2] : List (Fin 3)).all fun p =>
      decide (p = key.sender ∨
        bcPoll (bcSend {0, 1} p key true .finalize 1) key 1 = none ∧
          (key.sender = 2 →
            bcPoll (bcSend {0, 1} p key true (.corruptBroadcast (some [true])) 1) key 1 = none)))
      = true := by
  decide

/-- Local view rules: `openReady` rejects `false` and accepts `true`, `syncResponse` requires a
prior `syncChallenge`, recorded bits are write-once, and `get_insert_self`, `get_record_self`, and
`allOpenStarted_iff` instantiate cleanly. -/
example :
    let v0 : AuthGMWWordState.PubState 3 := {}
    let vCh := v0.record 1 2 (.syncChallenge sk3) true
    let vResp := vCh.record 1 2 (.syncResponse sk3) false
    let o0 : AuthGMWWordState.PubState 2 :=
      ({} : AuthGMWWordState.PubState 2).record 0 1 (.openReady 0 0 1) true
    let o1 := o0.record 0 1 (.openReady 1 0 1) true
    (v0.record 1 2 (.openReady 2 1 0) false).get (.openReady 2 1 0) = none ∧
      (v0.record 1 2 (.openReady 2 1 0) true).get (.openReady 2 1 0) = some true ∧
      (v0.record 1 2 (.syncResponse sk3) false).get (.syncResponse sk3) = none ∧
      vResp.get (.syncResponse sk3) = some false ∧
      (vCh.record 1 2 (.syncChallenge sk3) false).get (.syncChallenge sk3) = some true ∧
      (v0.insert (.openReady 2 1 0) true).get (.openReady 2 1 0) = some true ∧
      (v0.record 1 2 (.syncChallenge sk3) false).get (.syncChallenge sk3) = some false ∧
      AuthGMWWordState.allOpenStarted o0 0 1 = false ∧
      AuthGMWWordState.allOpenStarted o1 0 1 = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    AuthGMWWordState.PubState.get_insert_self rfl _,
    AuthGMWWordState.PubState.get_record_self (by decide) rfl rfl (fun _ h => by cases h),
    by decide,
    AuthGMWWordState.PubState.allOpenStarted_iff.mpr fun k => by fin_cases k <;> decide⟩

/-! #### Agreed bits, `ViewsAgree`, and write isolation -/

/-- Honest send fixes its own agreed bit (even under subsequent backdoor queries and without
`inBounds` via `agreedBit_send_self`) and leaves other `inBounds` keys at `none`. -/
example {κ : ℕ} {key key' : AuthGMWBCKey 3} (hs : key.sender ∉ ({0, 1} : Finset (Fin 3)))
    (hb : key.inBounds κ) (hcap : key.index κ < authGMWBCCap 3 bcCap κ)
    (hb' : key'.inBounds κ) (hne : key' ≠ key) (b : Bool) (q : MultiBCBackQ 3) :
    let s := ((MultiBCState.init (authGMWBCCap 3 bcCap κ) 1 {0, 1}).onInput key.sender
      (key.bcSid κ, .broadcast [b])).2
    agreedBit {0, 1} κ (s.onBackdoor q).2 key = some b ∧
      agreedBit {0, 1} κ s key' = none := by
  have hinv := BroadcastInv.init ({0, 1} : Finset (Fin 3)) (authGMWBCCap 3 bcCap κ)
  refine ⟨?_, ?_⟩
  · rw [agreedBit_onBackdoor_of_honest _ q hs, agreedBit_send_self hinv hs hcap b, agreedBit_init]
    rfl
  · rw [agreedBit_send hinv hs hb hcap b hb', ite_eq_right hne, agreedBit_init]

/-- Persistence and non-sender invariance under `C = {0, 1}` and `C = {0}` (including a corrupt
sender's own input on its own session). -/
example (s : MultiBCState 3) {κ : ℕ} (q : MultiBCBackQ 3) (qi : MultiBCInput 3)
    {key key' : AuthGMWBCKey 3} {b : Bool} (h : agreedBit {0, 1} κ s key = some b)
    (hk : key.sender = 2) (hk' : key'.sender = 0) :
    agreedBit {0, 1} κ (s.onBackdoor q).2 key = some b ∧
      agreedBit {0} κ (s.onInput 1 qi).2 key = agreedBit {0} κ s key ∧
      agreedBit {0} κ (s.onInput 0 qi).2 key = agreedBit {0} κ s key ∧
      agreedBit {0} κ (s.onInput 0 qi).2 key' = agreedBit {0} κ s key' :=
  ⟨agreedBit_onBackdoor_of_some q h,
    agreedBit_onInput_of_ne_sender s (fun _ => by rw [hk]; decide) qi,
    agreedBit_onInput_of_ne_sender s (fun _ => by rw [hk]; decide) qi,
    agreedBit_onInput_of_ne_sender s (fun hc => absurd (by rw [hk']; decide) hc) qi⟩

/-- End-to-end `ViewsAgree` lifecycle at `n = 3, C = {0}` (honest `2` sends, adversary finalizes and
delivers to honest `1`, honest `1` polls and records, both agree), plus a negative witness showing
an unbroadcast honest-view entry violates `ViewsAgree`. -/
example :
    let C : Finset (Fin 3) := {0}
    let key : AuthGMWBCKey 3 := .syncChallenge sk3
    let s0 := MultiBCState.init (authGMWBCCap 3 bcCap 1) 1 C
    let st0 : AuthGMWBCWordState 3 := {}
    let s1 := (s0.onInput 2 (key.bcSid 1, .broadcast [true])).2
    let st1 := st0.recordAt 1 2 2 key true
    let s2 := ((s1.onBackdoor (key.bcSid 1, .finalize)).2.onBackdoor (key.bcSid 1, .deliver 1)).2
    let s3 := (s2.onInput 1 (key.bcSid 1, .poll)).2
    let st2 := st1.recordAt 1 2 1 key true
    ViewsAgree C 1 2 st2.view s3 ∧
      (∀ b₁ b₂, (st2.view 1).get key = some b₁ → (st2.view 2).get key = some b₂ → b₁ = b₂) ∧
      agreedBit C 1 s2 key = some true ∧
      ¬ ViewsAgree C 1 2 st1.view s0 ∧
      ViewsAgree C 1 2 (st0.recordAt 1 2 0 (.syncResponse sk3) true).view s0 ∧
      ViewsAgree C 1 2 (st0.recordAt 1 2 0 (.syncResponse sk3) true).view
        (s0.onInput 0 ((AuthGMWBCKey.syncResponse sk3).bcSid 1, .broadcast [true])).2 := by
  intro C key s0 st0 s1 st1 s2 s3 st2
  have hi0 : BroadcastInv C (authGMWBCCap 3 bcCap 1) s0 := BroadcastInv.init C _
  have hv0 : ViewsAgree C 1 2 st0.view s0 := ViewsAgree.init C 1 2 s0
  have hv1 : ViewsAgree C 1 2 st1.view s1 :=
    hv0.recordAt_send (key := key) (b := true) hi0 (by decide) fun _ h => by
      rw [agreedBit_init] at h; cases h
  have hi1 : BroadcastInv C (authGMWBCCap 3 bcCap 1) s1 :=
    hi0.onInput 2 _ fun _ hm _ _ => ⟨true, by cases hm; rfl⟩
  have hi2 : BroadcastInv C (authGMWBCCap 3 bcCap 1) s2 :=
    (hi1.onBackdoor _).onBackdoor _
  have hv2 : ViewsAgree C 1 2 st1.view s2 := (hv1.onBackdoor _).onBackdoor _
  have hp : multiBCReadBit (s2.onInput 1 (key.bcSid 1, .poll)).1 = some true := by decide
  have hv3 : ViewsAgree C 1 2 st2.view s3 := hv2.recordAt_poll hi2 hp
  let keyC : AuthGMWBCKey 3 := .syncResponse sk3
  have hCorruptAgreed : ViewsAgree C 1 2 (st0.recordAt 1 2 0 keyC true).view s0 :=
    hv0.recordAt_of_agreed 0 fun h => absurd (by decide) h
  have hCorruptSend : ViewsAgree C 1 2 (st0.recordAt 1 2 keyC.sender keyC true).view
      (s0.onInput keyC.sender (keyC.bcSid 1, .broadcast [true])).2 :=
    hv0.recordAt_send (key := keyC) (b := true) hi0 (by decide) fun _ h => by
      rw [agreedBit_init] at h; cases h
  refine ⟨hv3, fun _ _ h₁ h₂ => hv3.agree (by decide) (by decide) h₁ h₂,
    agreedBit_of_poll hi2 hp, fun hbad => ?_, hCorruptAgreed, hCorruptSend⟩
  have hag := (hbad.entry 2 (by decide) key true (by decide)).2.2
  rw [agreedBit_init] at hag
  cases hag

/-- Write isolation: `.step` leaves every non-broadcaster's view untouched (and every view untouched
on `finalizeWire` and `abort`), and `.recv` leaves every other party's view untouched. -/
example (st : AuthGMWBCWordState 3) (y : AuthGMWNetR × AuthGMWBCWordState 3) :
    (y ∈ OracleComp.support (authGMWBCNetHandle 1 2 {0} (.step (.syncChallenge sk3 false)) st) →
        y.2.view 1 = st.view 1) ∧
      (y ∈ OracleComp.support (authGMWBCNetHandle 1 2 {0}
          (.step (.finalizeWire 0 (.gate (.const true)))) st) →
        ∀ j, y.2.view j = st.view j) ∧
      (y ∈ OracleComp.support (authGMWBCNetHandle 1 2 {0} (.recv 1 (.syncChallenge sk3)) st) →
        y.2.view 2 = st.view 2) :=
  ⟨view_step_of_ne (fun _ hk => by cases hk; decide),
    fun hy _ => view_step_of_ne (fun _ hk => by cases hk) hy,
    view_recv_of_ne (by decide)⟩

/-! #### Handler rejection and `startOpen` / `sendOpen` isolation -/

/-- Corrupt `recv`, invalid-key `recv`, corrupt-sender broadcasting steps, and an honest-sender
invalid-key `syncChallenge` (even on an off-image state whose local view already stores that key)
all return `pure (.ack, st)` with zero subroutine calls. -/
example (st : AuthGMWBCWordState 3) (key : AuthGMWBCKey 3) :
    let badSk : AuthGMWSyncKey 3 := ⟨0, 2, .share, 2, 0⟩
    let stOff : AuthGMWBCWordState 3 :=
      { st with view := Function.update st.view 2 ((st.view 2).insert (.syncChallenge badSk) true) }
    authGMWBCNetHandle 1 2 {0, 1} (.recv 1 key) st = pure (.ack, st) ∧
      authGMWBCNetHandle 1 2 {0, 1} (.recv 2 (.syncChallenge badSk)) st = pure (.ack, st) ∧
      authGMWBCNetHandle 1 2 {0, 1} (.step (.syncChallenge ⟨2, 0, .share, 0, 0⟩ true)) st =
        pure (.ack, st) ∧
      authGMWBCNetHandle 1 2 {0, 1} (.step (.syncRespond sk3 true)) st = pure (.ack, st) ∧
      authGMWBCNetHandle 1 2 {0, 1} (.step (.startOpen 0 1 2)) st = pure (.ack, st) ∧
      authGMWBCNetHandle 1 2 {0, 1} (.step (.syncChallenge badSk false)) stOff =
        pure (.ack, stOff) :=
  ⟨ite_eq_right fun h => absurd (by decide) h.1,
    ite_eq_right fun h => absurd h.2 (by decide),
    ite_eq_right fun h => absurd (by decide) h.1,
    ite_eq_right fun h => absurd (by decide) h.1,
    ite_eq_right fun h => absurd (by decide) h.1,
    ite_eq_right fun h => absurd h.2 (by decide)⟩

/-- Honest `startOpen` at `n = 2` retains `openStarted` in `party 0`, broadcasts `[true]` on slot
`0`, and records `openReady 0 0 1` in `view 0` only (not `view 1`). Subsequently `sendOpen 0 0 1`
remains blocked while `openReady 1 0 1` is only in `view 1`, and proceeds once `view 0` records
it. -/
example :
    let p0 : AuthGMWWordState.PartyState 2 :=
      { wire := { ready := [0], zeroCommitted := true }, openSt := { openVote := [(0, 1)] } }
    let st0 : AuthGMWBCWordState 2 := { party := Function.update (fun _ => {}) 0 p0 }
    let p0' : AuthGMWWordState.PartyState 2 :=
      { p0 with openSt := { p0.openSt with openStarted := [(0, 1)] } }
    let st1 : AuthGMWBCWordState 2 :=
      ({ st0 with party := Function.update st0.party 0 p0' } : AuthGMWBCWordState 2).recordAt
        0 1 0 (.openReady 0 0 1) true
    let stBefore := st1.recordAt 0 1 1 (.openReady 1 0 1) true
    let stAfter := stBefore.recordAt 0 1 0 (.openReady 1 0 1) true
    let p0'' : AuthGMWWordState.PartyState 2 :=
      { p0' with openSt := { p0'.openSt with openSent := [(0, 1)] } }
    let stSent : AuthGMWBCWordState 2 :=
      { stAfter with party := Function.update stAfter.party 0 p0'' }
    let e0 : Fin (pairCount 2) := findPair (0 : Fin 2) 1 (by decide)
    let rRole := pairRoleOf (1 : Fin 2) 0
    (st1.party 0).openSt.openStarted = [(0, 1)] ∧
      (st1.view 0).get (.openReady 0 0 1) = some true ∧
      (st1.view 1).get (.openReady 0 0 1) = none ∧
      authGMWBCNetHandle 0 1 ∅ (.step (.startOpen 0 0 1)) st0 =
        (ProbOracleComp.query (spec := AuthGMWBCSubSpec 2)
            ⟨e0.succ.succ, 0, .reqMul (mpGMWMulId 0 0 (.pad rRole)) (mpGMWSpecPad 0 0 rRole)⟩ >>=
          fun _ => qAuthGMWBC 0 ((AuthGMWBCKey.openReady 0 0 1).bcSid 0) (.broadcast [true]) >>=
            fun _ => pure (.ack, st1)) ∧
      authGMWBCNetHandle 0 1 ∅ (.step (.sendOpen 0 0 1)) stBefore = pure (.ack, stBefore) ∧
      authGMWBCNetHandle 0 1 ∅ (.step (.sendOpen 0 0 1)) stAfter =
        (ProbOracleComp.query (spec := AuthGMWBCSubSpec 2)
            ⟨e0.succ.succ, 0, .queryMul (mpGMWMulId 0 0 (.pad rRole))⟩ >>= fun rm =>
          match authGMWExtractMulShare rm with
          | some _ =>
            ProbOracleComp.query (spec := AuthGMWBCSubSpec 2)
                ⟨e0.succ.succ, 0, .openLin (mpGMWPairLinOpen 0 0 rRole)⟩ >>= fun _ =>
              pure (.ack, stSent)
          | none => pure (.ack, stAfter)) ∧
      authGMWBCNetHandle 0 1 ∅ (.step (.sendOpen 0 0 1)) stAfter ≠ pure (.ack, stAfter) := by
  intro p0 st0 p0' st1 stBefore stAfter p0'' stSent e0 rRole
  have hAfter : authGMWBCNetHandle 0 1 ∅ (.step (.sendOpen 0 0 1)) stAfter =
      (ProbOracleComp.query (spec := AuthGMWBCSubSpec 2)
          ⟨e0.succ.succ, 0, .queryMul (mpGMWMulId 0 0 (.pad rRole))⟩ >>= fun rm =>
        match authGMWExtractMulShare rm with
        | some _ =>
          ProbOracleComp.query (spec := AuthGMWBCSubSpec 2)
              ⟨e0.succ.succ, 0, .openLin (mpGMWPairLinOpen 0 0 rRole)⟩ >>= fun _ =>
            pure (.ack, stSent)
        | none => pure (.ack, stAfter)) := by
    change (ProbOracleComp.query (spec := AuthGMWBCSubSpec 2) _ >>= _) = _
    refine congrArg (_ >>= ·) (funext fun rm : Option HComMulOutput => ?_)
    cases rm with
    | none => rfl
    | some o => cases o <;> rfl
  refine ⟨by decide, by decide, by decide, rfl, rfl, hAfter, fun h => ?_⟩
  rw [hAfter] at h
  change PFunctor.FreeM.liftBind _ _ = PFunctor.FreeM.pure _ at h
  cases h

/-! #### Concrete `UC.exec` broadcast rounds, isolation, and shared-`pub` separation -/

private def bcIdealSub (n : ℕ) (cap : ℕ → ℕ) : (j : Fin (pairCount n + 2)) →
    Protocol n (AuthGMWBCSubIn n j) (AuthGMWBCSubOut n j)
      (AuthGMWBCSubBackQ n j) (AuthGMWBCSubBackR n j) :=
  singleSlotProto (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
    (fMultiBCWord n (authGMWBCCap n cap) multiBCBitMsgCap).toProtocol
    (authGMWSubFamily n cap)

private theorem eval_exec_bc_eq_idealSub {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput (AuthGMWBCRealQ n) (AuthGMWBCRealR n))
    (κ : ℕ) (z : List Bool) :
    (exec (authGMWWordProtocolOfBC n cap) (dummyAdversary n _ _) C Z κ z).eval =
      (exec (composeHetFamily (authGMWHybridWordOfBC n cap) (bcIdealSub n cap))
        (dummyAdversary n _ _) C Z κ z).eval :=
  eval_exec_composeHetFamily_congr (authGMWHybridWordOfBC n cap)
    (Fin.cases (fun _ => rfl) fun j D =>
      eval_exec_authGMWSubFamilyWord_eq n cap j (dummyAdversary n _ _) C D κ [])
    (dummyAdversary n _ _) Z z

private theorem eval_unifFin_bind {m : ℕ} {p : ProbComp Bool} {k : Fin (m + 1) → ProbComp Bool}
    (h : p = ProbComp.unifFin m >>= k) (hk : ∀ x, (k x).eval = PMF.pure true) :
    p.eval = PMF.pure true := by
  rw [h, ProbComp.eval_bind]
  simp only [hk, PMF.bind_const]

private abbrev BCEnvSpec (n : ℕ) :=
  protocolSpec n (AuthGMWInput n) AuthGMWOutput (AuthGMWBCRealQ n) (AuthGMWBCRealR n)

private def bcEnvP {n : ℕ} (i : Fin n) (x : AuthGMWInput n) :
    ProbOracleComp (BCEnvSpec n) (Option AuthGMWOutput) :=
  ProbOracleComp.query (spec := BCEnvSpec n) (.inl (i, x))

private def bcEnvO {n : ℕ} (q : AuthGMWBCNetQ n) :
    ProbOracleComp (BCEnvSpec n) (AuthGMWBCRealR n) :=
  ProbOracleComp.query (spec := BCEnvSpec n) (.inr (.inr (.outer q)))

private def bcEnvB {n : ℕ} (j : Fin (pairCount n + 2)) (q : AuthGMWBCSubBackQ n j) :
    ProbOracleComp (BCEnvSpec n) (AuthGMWBCRealR n) :=
  ProbOracleComp.query (spec := BCEnvSpec n) (.inr (.inr (.sub j (.inr q))))

private def bcStatus {n : ℕ} : AuthGMWBCRealR n → Option (BroadcastBackR n (List Bool))
  | .inr (.inr ⟨j, r⟩) =>
    if h : j = 0 then
      match h ▸ r with
      | .inr br => some br
      | .inl _ => none
    else none
  | _ => none

private def mhBackOut {n : ℕ} : AuthGMWBCRealR n → Option (MultiHComOutput n)
  | .inr (.inr ⟨j, r⟩) =>
    if h : j = (0 : Fin (pairCount n + 1)).succ then
      match h ▸ r with
      | .inr mr => mr
      | .inl _ => none
    else none
  | _ => none

private def sk2 : AuthGMWSyncKey 2 := ⟨0, 1, .share, 0, 0⟩

/-- Two-party honest-execution environment (`n = 2, κ = 0, C = ∅`) running a `syncChallenge` /
`syncRespond` round through slot `0` (`fMultiBCWord`): after party `1` broadcasts its challenge and
the adversary finalizes and delivers it to party `0`, `syncRespond` *before* `recv 0` emits neither
a response broadcast nor an `fMultiHCom` opening; *after* `recv 0`, `syncRespond` broadcasts a
one-bit response `z` matching party `0`'s `fMultiHCom` opening for the exact challenge `ch`. -/
private def syncRoundEnv :
    Environment 2 (AuthGMWInput 2) AuthGMWOutput (AuthGMWBCRealQ 2) (AuthGMWBCRealR 2) :=
  fun _ _ => do
    let chKey : AuthGMWBCKey 2 := .syncChallenge sk2
    let respKey : AuthGMWBCKey 2 := .syncResponse sk2
    let jMH : Fin (pairCount 2 + 2) := (0 : Fin (pairCount 2 + 1)).succ
    let jPair : Fin (pairCount 2 + 2) := (⟨0, by decide⟩ : Fin (pairCount 2)).succ.succ
    let md := mpGMWMultiSlot 2 0 0 (sk2.kind.multiSlot 1)
    let mm := mpGMWMultiSlot 2 0 0 (.mask 1 .share 0)
    let pd := mpGMWPairSlot 0 0 sk2.kind.pairSlot
    let pm := mpGMWPairSlot 0 0 (.mask .share 0)
    let _ ← bcEnvP 0 (.gate 0 (.const true))
    let _ ← bcEnvO (.step (.startWire 0 0 (.gate (.const true))))
    let _ ← bcEnvO (.step (.syncCommitMask sk2))
    let _ ← bcEnvB jMH (.deliverCommit 0 md 1)
    let _ ← bcEnvB jMH (.deliverCommit 0 mm 1)
    let _ ← bcEnvB jPair (.hcomAnd (.hcom ⟨0, .deliverCommit pd⟩))
    let _ ← bcEnvB jPair (.hcomAnd (.hcom ⟨0, .deliverCommit pm⟩))
    let _ ← bcEnvO (.step (.syncChallenge sk2 false))
    let _ ← bcEnvB 0 (chKey.bcSid 0, .finalize)
    let _ ← bcEnvB 0 (chKey.bcSid 0, .deliver 0)
    let rCh ← bcEnvB 0 (chKey.bcSid 0, .poll)
    let ch := match bcStatus rCh with | some (.status (some [b]) _ _) => b | _ => false
    let ids := mpGMWSyncCheckIds 0 0 (1 : Fin 2) .share 0 ch
    let _ ← bcEnvO (.step (.syncRespond sk2 false))
    let rBefore ← bcEnvB 0 (respKey.bcSid 0, .poll)
    let oBefore ← bcEnvB jMH (.queryOpen 0 ids)
    let _ ← bcEnvO (.recv 0 chKey)
    let _ ← bcEnvO (.step (.syncRespond sk2 false))
    let rAfter ← bcEnvB 0 (respKey.bcSid 0, .poll)
    let oAfter ← bcEnvB jMH (.queryOpen 0 ids)
    let okCh := match bcStatus rCh with
      | some (.status (some [b]) (some (some [b'])) del) => b == b' && decide (del = {0})
      | _ => false
    let okBefore := match bcStatus rBefore with
      | some (.status none none del) => decide (del = ∅) && (mhBackOut oBefore).isNone
      | _ => false
    let okAfter := match bcStatus rAfter with
      | some (.status (some [z]) none del) =>
        decide (del = ∅) && decide (mhBackOut oAfter = some (.openedLin 0 ids z))
      | _ => false
    pure (okCh && okBefore && okAfter)

/-- Concrete `UC.exec` witness of slot-`0` `syncChallenge`/`syncRespond` delivery and pre-`recv`
isolation between two honest parties (`n = 2, κ = 0, C = ∅`). -/
example :
    (exec (authGMWWordProtocolOfBC 2 bcCap) (dummyAdversary 2 _ _) ∅ syncRoundEnv 0 []).eval =
      PMF.pure true := by
  rw [eval_exec_bc_eq_idealSub, exec_dummyAdversary]
  refine eval_unifFin_bind (m := 1) rfl fun x => ?_
  fin_cases x <;>
    refine eval_unifFin_bind (m := 1) rfl fun y => ?_ <;>
    fin_cases y <;>
    exact (congrArg ProbComp.eval (rfl : _ = pure true)).trans (ProbComp.eval_pure true)

/-- Matching schedule on the old shared-transcript `authGMWWordProtocol 2 bcCap`: without any
`recv`, `syncRespond` immediately observes party `1`'s challenge and returns `.pubBit (some _)`. -/
private def sharedPubSyncEnv :
    Environment 2 (AuthGMWInput 2) AuthGMWOutput (AuthGMWRealQ 2) (AuthGMWRealR 2) :=
  fun _ _ => do
    let sp := protocolSpec 2 (AuthGMWInput 2) AuthGMWOutput (AuthGMWRealQ 2) (AuthGMWRealR 2)
    let jMH : Fin (pairCount 2 + 1) := 0
    let jPair : Fin (pairCount 2 + 1) := (⟨0, by decide⟩ : Fin (pairCount 2)).succ
    let md := mpGMWMultiSlot 2 0 0 (sk2.kind.multiSlot 1)
    let mm := mpGMWMultiSlot 2 0 0 (.mask 1 .share 0)
    let pd := mpGMWPairSlot 0 0 sk2.kind.pairSlot
    let pm := mpGMWPairSlot 0 0 (.mask .share 0)
    let _ ← ProbOracleComp.query (spec := sp) (.inl (0, .gate 0 (.const true)))
    let _ ← ProbOracleComp.query (spec := sp)
      (.inr (.inr (.outer (.startWire 0 0 (.gate (.const true))))))
    let _ ← ProbOracleComp.query (spec := sp) (.inr (.inr (.outer (.syncCommitMask sk2))))
    let _ ← ProbOracleComp.query (spec := sp)
      (.inr (.inr (.sub jMH (.inr (.deliverCommit 0 md 1)))))
    let _ ← ProbOracleComp.query (spec := sp)
      (.inr (.inr (.sub jMH (.inr (.deliverCommit 0 mm 1)))))
    let _ ← ProbOracleComp.query (spec := sp)
      (.inr (.inr (.sub jPair (.inr (.hcomAnd (.hcom ⟨0, .deliverCommit pd⟩))))))
    let _ ← ProbOracleComp.query (spec := sp)
      (.inr (.inr (.sub jPair (.inr (.hcomAnd (.hcom ⟨0, .deliverCommit pm⟩))))))
    let rCh ← ProbOracleComp.query (spec := sp) (.inr (.inr (.outer (.syncChallenge sk2 false))))
    let rResp ← ProbOracleComp.query (spec := sp) (.inr (.inr (.outer (.syncRespond sk2 false))))
    pure (match rCh, rResp with
      | .inr (.inl (.pubBit (some _))), .inr (.inl (.pubBit (some _))) => true
      | _, _ => false)

/-- Separation witness against `authGMWWordProtocol 2 bcCap`: the shared-`pub` protocol produces a
`syncRespond` bit immediately without `recv`. -/
example :
    (exec (authGMWWordProtocol 2 bcCap) (dummyAdversary 2 _ _) ∅ sharedPubSyncEnv 0 []).eval =
      PMF.pure true := by
  rw [eval_exec_authGMWWordProtocol_eq, exec_dummyAdversary]
  refine eval_unifFin_bind (m := 1) rfl fun x => ?_
  fin_cases x <;>
    refine eval_unifFin_bind (m := 1) rfl fun y => ?_ <;>
    fin_cases y <;>
    exact (congrArg ProbComp.eval (rfl : _ = pure true)).trans (ProbComp.eval_pure true)

/-- Single-party `openReady` environment (`n = 1, κ = 0, C = ∅`): witnesses `startOpen` broadcasting
`[true]` on slot `0` (with no pairwise slot, `pairCount 1 = 0`), finalization, delivery, and
`recv`. -/
private def openReadyEnv1 :
    Environment 1 (AuthGMWInput 1) AuthGMWOutput (AuthGMWBCRealQ 1) (AuthGMWBCRealR 1) :=
  fun _ _ => do
    let key : AuthGMWBCKey 1 := .openReady 0 0 0
    let _ ← bcEnvP 0 (.gate 0 (.const true))
    let _ ← bcEnvP 0 (.openTo 0 0)
    let _ ← bcEnvO (.step (.initZero 0))
    let _ ← bcEnvO (.step (.startWire 0 0 (.gate (.const true))))
    let _ ← bcEnvO (.step (.finalizeWire 0 (.gate (.const true))))
    let r0 ← bcEnvB 0 (key.bcSid 0, .poll)
    let _ ← bcEnvO (.step (.startOpen 0 0 0))
    let r1 ← bcEnvB 0 (key.bcSid 0, .poll)
    let _ ← bcEnvB 0 (key.bcSid 0, .finalize)
    let _ ← bcEnvB 0 (key.bcSid 0, .deliver 0)
    let _ ← bcEnvO (.recv 0 key)
    let r2 ← bcEnvB 0 (key.bcSid 0, .poll)
    pure (match bcStatus r0, bcStatus r1, bcStatus r2 with
      | some (.status none none d0), some (.status (some [true]) none d1),
          some (.status (some [true]) (some (some [true])) d2) =>
        decide (d0 = ∅) && decide (d1 = ∅) && decide (d2 = {0})
      | _, _, _ => false)

/-- Concrete `UC.exec` witness of an `openReady` broadcast through slot `0` at `n = 1`. -/
example :
    (exec (authGMWWordProtocolOfBC 1 bcCap) (dummyAdversary 1 _ _) ∅ openReadyEnv1 0 []).eval =
      PMF.pure true := by
  rw [eval_exec_bc_eq_idealSub, exec_dummyAdversary]
  exact (congrArg ProbComp.eval (rfl : _ = pure true)).trans (ProbComp.eval_pure true)

/-! #### Strict-PPT, `PolyBounded`, port/codec, and `PolyTime` witnesses -/

/-- Non-vacuous strict-PPT certificates for `authGMWWordProtocolOfBC` and `authGMWHybridWordOfBC` at
`n = 1, 2, 3`, and for all three slot kinds of `authGMWBCSubFamily 3 bcCap`. -/
example :
    (authGMWWordProtocolOfBC 1 bcCap).IsPPT (authGMWPartyPort 1) (authGMWBCCompNetPort 1) ∧
      (authGMWWordProtocolOfBC 2 bcCap).IsPPT (authGMWPartyPort 2) (authGMWBCCompNetPort 2) ∧
      (authGMWWordProtocolOfBC 3 bcCap).IsPPT (authGMWPartyPort 3) (authGMWBCCompNetPort 3) ∧
      HetMultiHybridProtocol.IsPPT (authGMWHybridWordOfBC 1 bcCap) (authGMWPartyPort 1)
        (authGMWBCNetPort 1) (authGMWBCSubPartyPort 1) ∧
      HetMultiHybridProtocol.IsPPT (authGMWHybridWordOfBC 2 bcCap) (authGMWPartyPort 2)
        (authGMWBCNetPort 2) (authGMWBCSubPartyPort 2) ∧
      HetMultiHybridProtocol.IsPPT (authGMWHybridWordOfBC 3 bcCap) (authGMWPartyPort 3)
        (authGMWBCNetPort 3) (authGMWBCSubPartyPort 3) ∧
      (authGMWBCSubFamily 3 bcCap 0).IsPPT (multiBCPartyPort 3) (multiBCBackPort 3) ∧
      (authGMWBCSubFamily 3 bcCap (0 : Fin (pairCount 3 + 1)).succ).IsPPT
        (authGMWBCSubPartyPort 3 (0 : Fin (pairCount 3 + 1)).succ)
        (authGMWBCSubBackPort 3 (0 : Fin (pairCount 3 + 1)).succ) ∧
      (authGMWBCSubFamily 3 bcCap (⟨0, by decide⟩ : Fin (pairCount 3)).succ.succ).IsPPT
        (authGMWBCSubPartyPort 3 (⟨0, by decide⟩ : Fin (pairCount 3)).succ.succ)
        (authGMWBCSubBackPort 3 (⟨0, by decide⟩ : Fin (pairCount 3)).succ.succ) :=
  ⟨authGMWWordProtocolOfBC_isPPT 1 bcCap_polyTime,
    authGMWWordProtocolOfBC_isPPT 2 bcCap_polyTime,
    authGMWWordProtocolOfBC_isPPT 3 bcCap_polyTime,
    authGMWHybridWordOfBC_isPPT 1 bcCap_polyTime,
    authGMWHybridWordOfBC_isPPT 2 bcCap_polyTime,
    authGMWHybridWordOfBC_isPPT 3 bcCap_polyTime,
    authGMWBCSubFamily_isPPT 3 bcCap_polyTime 0,
    authGMWBCSubFamily_isPPT 3 bcCap_polyTime (0 : Fin (pairCount 3 + 1)).succ,
    authGMWBCSubFamily_isPPT 3 bcCap_polyTime (⟨0, by decide⟩ : Fin (pairCount 3)).succ.succ⟩

/-- Caller hypotheses for `composeHetFamily_isPPT_of_steady` (reply-bound-independent growth,
polynomial-time request-cost budget, and state-independent request-cost soundness) plus
`PolyBounded` call budgets (including `n = 0` and superpolynomial `cap κ = 2 ^ κ`). -/
example (p : PPTParam 3) (b : ℕ) (w : List Bool) (s : AuthGMWBCWordState 3) :
    (authGMWHybridWordOfBCCert 3 bcCap_polyTime).growth ⟨p.secParam, b, p.corrupted⟩ w ≤
        (authGMWHybridWordOfBCCert 3 bcCap_polyTime).growth p w ∧
      ComputableInPolyTime
        (fun x : PPTParam 3 × List Bool => authGMWHybridWordOfBCBudget 3 bcCap x.1 x.2)
        (encProd (encPPTParam 3) encBits) encUnary ∧
      OracleComp.IsCostBounded (hetMultiPartyInterface (authGMWBCSubPartyPort 3)).requestCost
        (((authGMWHybridWordOfBC 3 bcCap p.secParam p.corrupted).handle
          (.inr ((authGMWBCNetPort 3).queryDecoder.decode w))).run s)
        (authGMWHybridWordOfBCBudget 3 bcCap p w) ∧
      (∀ j, (authGMWBCSubFamily 3 (fun κ => 2 ^ κ) j).PolyBounded 1) ∧
      (authGMWHybridWordOfBC 0 (fun κ => 2 ^ κ)).PolyBounded
        (Polynomial.C (authGMWBCHybridBudget 0)) ∧
      (authGMWWordProtocolOfBC 0 (fun κ => 2 ^ κ)).PolyBounded
        (Polynomial.C (authGMWBCProtocolBudget 0)) ∧
      (authGMWWordProtocolOfBC 3 (fun κ => 2 ^ κ)).PolyBounded
        (Polynomial.C (authGMWBCProtocolBudget 3)) :=
  ⟨authGMWHybridWordOfBCCert_growth_replyBound 3 bcCap_polyTime p b w,
    computable_authGMWHybridWordOfBCBudget 3 bcCap_polyTime,
    isCostBounded_authGMWHybridWordOfBC bcCap p (.inr (), w) s,
    authGMWBCSubFamily_polyBounded 3 (fun κ => 2 ^ κ),
    authGMWHybridWordOfBC_polyBounded 0 (fun κ => 2 ^ κ),
    authGMWWordProtocolOfBC_polyBounded 0 (fun κ => 2 ^ κ),
    authGMWWordProtocolOfBC_polyBounded 3 (fun κ => 2 ^ κ)⟩

/-- State-codec and composed-port round-trips at `n = 3` (including a pairwise slot `e.succ.succ`),
additive view/key length bounds, and the public `PolyTime` helpers prepared for the relay. -/
example (st : AuthGMWBCWordState 3) (pub : AuthGMWWordState.PubState 3) :
    let qPair : AuthGMWBCRealQ 3 :=
      .inr (.sub (⟨0, by decide⟩ : Fin (pairCount 3)).succ.succ (.inr (.queryMul 5)))
    let qRecv : AuthGMWBCRealQ 3 := .inr (.outer (.recv 2 (.syncChallenge sk3)))
    (authGMWBCWordStateDecoder 3).decode (encAuthGMWBCWordState 3 st) = st ∧
      (authGMWBCRealNetPort 3).queryDecoder.decode ((authGMWBCRealNetPort 3).query qPair) = qPair ∧
      (authGMWBCRealNetPort 3).queryDecoder.decode ((authGMWBCRealNetPort 3).query qRecv) = qRecv ∧
      (AuthGMWWordState.encPubState 3 (pub.record 1 2 (.syncChallenge sk3) true)).length ≤
        (AuthGMWWordState.encPubState 3 pub).length +
          (8 * (encAuthGMWBCKey 3 (.syncChallenge sk3)).length + 16) ∧
      (encAuthGMWBCKey 3 (.openReady 2 1 0)).length ≤
        (encAuthGMWNetQ 3 (.startOpen 2 1 0)).length ∧
      ComputableInPolyTime (authGMWBCCap 3 bcCap) encUnary encNat ∧
      ComputableInPolyTime (fun p : AuthGMWSyncKey 3 × Bool => AuthGMWNetQ.syncChallenge p.1 p.2)
        (encProd (encAuthGMWSyncKey 3) encBool) (encAuthGMWNetQ 3) ∧
      ComputableInPolyTime (fun p : AuthGMWSyncKey 3 × Bool => AuthGMWNetQ.syncRespond p.1 p.2)
        (encProd (encAuthGMWSyncKey 3) encBool) (encAuthGMWNetQ 3) ∧
      ComputableInPolyTime (fun t : Fin 3 × ℕ × Fin 3 => AuthGMWNetQ.startOpen t.1 t.2.1 t.2.2)
        (encAuthGMWOpenReady 3) (encAuthGMWNetQ 3) ∧
      Cslib.Probability.IsOraclePPTOn (Operation := Unit)
        (encProd encNat (encAuthGMWBCKey 3)) encBool
        (fun p => match p.2 with | .openReady _ _ _ => pure true | _ => pure false) :=
  ⟨Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _,
    length_authGMWView_record_le 1 2 (.syncChallenge sk3) true pub,
    length_authGMWNetQ_bcKey_le (q := .startOpen 2 1 0) rfl,
    computable_authGMWBCCap 3 bcCap_polyTime,
    computable_authGMWNetQ_syncChallenge (.fst _ _) (.snd _ _),
    computable_authGMWNetQ_syncRespond (.fst _ _) (.snd _ _),
    computable_authGMWNetQ_startOpen (.fst _ _) ((ComputableInPolyTime.fst _ _).comp (.snd _ _))
      ((ComputableInPolyTime.snd _ _).comp (.snd _ _)),
    isOraclePPTOn_of_authGMWBCKey_snd
      (f := fun p : ℕ × AuthGMWBCKey 3 =>
        match p.2 with | .openReady _ _ _ => pure true | _ => pure false)
      ((ComputableInPolyTime.const false).isPPTOn.isOraclePPTOn.of_eq fun _ =>
        ProbOracleComp.sample_pure _)
      ((ComputableInPolyTime.const false).isPPTOn.isOraclePPTOn.of_eq fun _ =>
        ProbOracleComp.sample_pure _)
      ((ComputableInPolyTime.const true).isPPTOn.isOraclePPTOn.of_eq fun _ =>
        ProbOracleComp.sample_pure _)⟩

/-! #### Relay, simulator strict PPT, emulation steps, and refutation witnesses -/

open AuthGMWBCRelay Cslib.Probability
open scoped NNReal

private theorem bcCap_polynomiallyBounded : PolynomiallyBounded bcCap :=
  PolynomiallyBounded.id.add (.const 1)

/-- `openProbe?` boundary behavior (`none` at `n = 1`, `some` at `n = 2, 3`), concrete
`relayStateDecoder` and `relay1StateDecoder` round-trips, and `dummyAdversary` eligibility for
`authGMWOfBCSource`. -/
example (s3 : AuthGMWBCRelayState 3) (s1 : Relay1State) :
    openProbe? (0 : Fin 1) 0 = none ∧
      (openProbe? (0 : Fin 2) 0).isSome = true ∧
      (openProbe? (0 : Fin 2) 1).isSome = true ∧
      (openProbe? (2 : Fin 3) 2).isSome = true ∧
      (openProbe? (0 : Fin 3) 2).isSome = true ∧
      (∃ (eB : MultiBCState 3 ↪ List Bool) (dB : Decoder eB),
        (relayStateDecoder dB).decode (encRelayState 3 eB s3) = s3) ∧
      (∃ (eB : MultiBCState 1 ↪ List Bool) (dB : Decoder eB),
        (relay1StateDecoder dB).decode (encRelay1State eB s1) = s1) ∧
      (authGMWOfBCSource 1 (authGMWBCRealNetPort 1)).Eligible (authGMWBCRealNetPort 1)
        (dummyAdversary 1 _ _) ∧
      (authGMWOfBCSource 2 (authGMWBCRealNetPort 2)).Eligible (authGMWBCRealNetPort 2)
        (dummyAdversary 2 _ _) ∧
      (authGMWOfBCSource 3 (authGMWBCRealNetPort 3)).Eligible (authGMWBCRealNetPort 3)
        (dummyAdversary 3 _ _) := by
  obtain ⟨eB3, dB3, _⟩ := fMultiBCWord_exists_computable_steps 3
    (computable_authGMWBCCap 3 bcCap_polyTime) (msgCap := multiBCBitMsgCap) (.const 1)
  obtain ⟨eB1, dB1, _⟩ := fMultiBCWord_exists_computable_steps 1
    (computable_authGMWBCCap 1 bcCap_polyTime) (msgCap := multiBCBitMsgCap) (.const 1)
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    ⟨eB3, dB3, (relayStateDecoder dB3).decode_enc s3⟩,
    ⟨eB1, dB1, (relay1StateDecoder dB1).decode_enc s1⟩,
    authGMWOfBCSource_eligible_dummy 1, authGMWOfBCSource_eligible_dummy 2,
    authGMWOfBCSource_eligible_dummy 3⟩

/-- Exact relay execution equality across `n = 0`, `n = 1` (both `C = {0}` and `cap = 0`),
`n = 2` (`∅`, `{0}`), and `n = 3` (`∅`, `{0}`, `{0, 1}`, `Finset.univ`), plus unrestricted exact
`n = 1` ideal-world simulation (`∅`, `{0}`). -/
example
    (Z0 : Environment 0 (AuthGMWInput 0) AuthGMWOutput (AuthGMWBCRealQ 0) (AuthGMWBCRealR 0))
    (Z1 : Environment 1 (AuthGMWInput 1) AuthGMWOutput (AuthGMWBCRealQ 1) (AuthGMWBCRealR 1))
    (Z2 : Environment 2 (AuthGMWInput 2) AuthGMWOutput (AuthGMWBCRealQ 2) (AuthGMWBCRealR 2))
    (Z3 : Environment 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWBCRealQ 3) (AuthGMWBCRealR 3))
    (κ : ℕ) (z : List Bool) :
    (exec (authGMWWordProtocolOfBC 0 bcCap) (dummyAdversary 0 _ _) ∅ Z0 κ z).eval =
        (exec (authGMWWordProtocol 0 bcCap) (authGMWBCRelay 0 bcCap) ∅ Z0 κ z).eval ∧
      (exec (authGMWWordProtocolOfBC 1 bcCap) (dummyAdversary 1 _ _) {0} Z1 κ z).eval =
        (exec (authGMWWordProtocol 1 bcCap) (authGMWBCRelay 1 bcCap) {0} Z1 κ z).eval ∧
      (exec (authGMWWordProtocolOfBC 1 fun _ => 0) (dummyAdversary 1 _ _) ∅ Z1 κ z).eval =
        (exec (authGMWWordProtocol 1 fun _ => 0) (authGMWBCRelay 1 fun _ => 0) ∅ Z1 κ z).eval ∧
      (∀ C ∈ ([∅, {0}] : List (Finset (Fin 2))),
        (exec (authGMWWordProtocolOfBC 2 bcCap) (dummyAdversary 2 _ _) C Z2 κ z).eval =
          (exec (authGMWWordProtocol 2 bcCap) (authGMWBCRelay 2 bcCap) C Z2 κ z).eval) ∧
      (∀ C ∈ ([∅, {0}, {0, 1}, Finset.univ] : List (Finset (Fin 3))),
        (exec (authGMWWordProtocolOfBC 3 bcCap) (dummyAdversary 3 _ _) C Z3 κ z).eval =
          (exec (authGMWWordProtocol 3 bcCap) (authGMWBCRelay 3 bcCap) C Z3 κ z).eval) ∧
      (∀ C ∈ ([∅, {0}] : List (Finset (Fin 1))),
        (exec (authGMWWordProtocolOfBC 1 bcCap) (dummyAdversary 1 _ _) C Z1 κ z).eval =
          (exec (fAuthGMWWord 1 bcCap).toProtocol (authGMWSimWordOfBC 1 bcCap) C Z1 κ z).eval) :=
  ⟨eval_exec_authGMWWordProtocolOfBC_eq bcCap ∅ Z0 κ z (fun h => by cases h),
    eval_exec_authGMWWordProtocolOfBC_eq bcCap {0} Z1 κ z (fun _ => .inl ⟨0, by simp⟩),
    eval_exec_authGMWWordProtocolOfBC_eq (fun _ => 0) ∅ Z1 κ z (fun _ => .inr rfl),
    fun C _ => eval_exec_authGMWWordProtocolOfBC_eq bcCap C Z2 κ z (fun h => by omega),
    fun C _ => eval_exec_authGMWWordProtocolOfBC_eq bcCap C Z3 κ z (fun h => by omega),
    fun C _ => eval_exec_authGMWWordProtocolOfBC_one_eq bcCap C Z1 κ z⟩

/-- Sharpness witness for `eval_exec_authGMWWordProtocolOfBC_eq`'s `n = 1` premise: on
`openReadyEnv1` (`n = 1, C = ∅, κ = 0, bcCap 0 = 1`), `authGMWBCRelay 1 bcCap` against
`authGMWWordProtocol 1 bcCap` yields `PMF.pure false`, whereas `authGMWWordProtocolOfBC 1 bcCap`
and `(fAuthGMWWord 1 bcCap).toProtocol` under `authGMWSimWordOfBC 1 bcCap` both yield
`PMF.pure true`. -/
example :
    (exec (authGMWWordProtocol 1 bcCap) (authGMWBCRelay 1 bcCap) ∅ openReadyEnv1 0 []).eval =
        PMF.pure false ∧
      (exec (fAuthGMWWord 1 bcCap).toProtocol (authGMWSimWordOfBC 1 bcCap) ∅
        openReadyEnv1 0 []).eval = PMF.pure true ∧
      (exec (authGMWWordProtocolOfBC 1 bcCap) (dummyAdversary 1 _ _) ∅ openReadyEnv1 0 []).eval ≠
        (exec (authGMWWordProtocol 1 bcCap) (authGMWBCRelay 1 bcCap) ∅
          openReadyEnv1 0 []).eval := by
  have hrel : (exec (authGMWWordProtocol 1 bcCap) (authGMWBCRelay 1 bcCap) ∅
      openReadyEnv1 0 []).eval = PMF.pure false := by
    rw [eval_exec_oldProto_eq_abs]
    exact (congrArg ProbComp.eval (rfl : _ = pure false)).trans (ProbComp.eval_pure false)
  have hreal : (exec (authGMWWordProtocolOfBC 1 bcCap) (dummyAdversary 1 _ _) ∅
      openReadyEnv1 0 []).eval = PMF.pure true := by
    rw [eval_exec_bc_eq_idealSub, exec_dummyAdversary]
    exact (congrArg ProbComp.eval (rfl : _ = pure true)).trans (ProbComp.eval_pure true)
  refine ⟨hrel, (eval_exec_authGMWWordProtocolOfBC_one_eq bcCap ∅ openReadyEnv1 0 []).symm.trans
    hreal, fun heq => ?_⟩
  have htf : (PMF.pure true : PMF Bool) true = (PMF.pure false : PMF Bool) true :=
    congrFun (congrArg DFunLike.coe (hreal.symm.trans (heq.trans hrel))) true
  simp at htf

/-- Steadiness and strict-PPT certificates for `authGMWBCRelay`, `authGMWSimWordOfBC`, `compSim`,
`singleSlotSim` slot-`0` replacement, and both protocol endpoints across `n = 1, 2, 3`, including
superpolynomial binary capacity `cap κ = 2 ^ κ`. -/
example :
    SteadyAdversaryAdmissible (authGMWRealNetPort 1) (authGMWBCRealNetPort 1)
        (authGMWBCRelay 1 bcCap) ∧
      SteadyAdversaryAdmissible (authGMWRealNetPort 2) (authGMWBCRealNetPort 2)
        (authGMWBCRelay 2 bcCap) ∧
      SteadyAdversaryAdmissible (authGMWRealNetPort 3) (authGMWBCRealNetPort 3)
        (authGMWBCRelay 3 fun κ => 2 ^ κ) ∧
      SteadyAdversaryAdmissible (authGMWIdealNetPort 1) (authGMWBCRealNetPort 1)
        (authGMWSimWordOfBC 1 bcCap) ∧
      SteadyAdversaryAdmissible (authGMWIdealNetPort 3) (authGMWBCRealNetPort 3)
        (authGMWSimWordOfBC 3 fun κ => 2 ^ κ) ∧
      (authGMWSimWordOfBC 1 bcCap).IsPPT (authGMWIdealNetPort 1) (authGMWBCRealNetPort 1) ∧
      (authGMWSimWordOfBC 2 bcCap).IsPPT (authGMWIdealNetPort 2) (authGMWBCRealNetPort 2) ∧
      (authGMWSimWordOfBC 3 fun κ => 2 ^ κ).IsPPT (authGMWIdealNetPort 3)
        (authGMWBCRealNetPort 3) ∧
      (compSim (authGMWSimWordOfBC 2 bcCap) (dummyAdversary 2 _ _)).IsPPT
        (authGMWIdealNetPort 2) (authGMWBCRealNetPort 2) ∧
      (compSim (authGMWSimWordOfBC 1 bcCap) (singleSlotSim (SubIn := AuthGMWBCSubIn 1)
        (SubOut := AuthGMWBCSubOut 1) (TailNQ := AuthGMWSubBackQ 1) (TailNR := AuthGMWSubBackR 1)
        (AuthGMWInput 1) AuthGMWOutput (AuthGMWBCNetQ 1) AuthGMWNetR
        (dummyAdversary 1 _ _))).IsPPT (authGMWIdealNetPort 1) (authGMWBCRealNetPort 1) ∧
      (compSim (authGMWSimWordOfBC 3 bcCap) (singleSlotSim (SubIn := AuthGMWBCSubIn 3)
        (SubOut := AuthGMWBCSubOut 3) (TailNQ := AuthGMWSubBackQ 3) (TailNR := AuthGMWSubBackR 3)
        (AuthGMWInput 3) AuthGMWOutput (AuthGMWBCNetQ 3) AuthGMWNetR
        (dummyAdversary 3 _ _))).IsPPT (authGMWIdealNetPort 3) (authGMWBCRealNetPort 3) ∧
      (authGMWWordProtocolOfBC 3 fun κ => 2 ^ κ).IsPPT (authGMWPartyPort 3)
        (authGMWBCCompNetPort 3) ∧
      (fAuthGMWWord 1 bcCap).IsPPT (authGMWPartyPort 1) (authGMWBackPort 1) ∧
      (fAuthGMWWord 3 fun κ => 2 ^ κ).IsPPT (authGMWPartyPort 3) (authGMWBackPort 3) :=
  let hpow := ComputableInPolyTime.binary_two_pow
  ⟨steadyAdversaryAdmissible_authGMWBCRelay 1 bcCap_polyTime,
    steadyAdversaryAdmissible_authGMWBCRelay 2 bcCap_polyTime,
    steadyAdversaryAdmissible_authGMWBCRelay 3 hpow,
    steadyAdversaryAdmissible_authGMWSimWordOfBC 1 bcCap_polyTime,
    steadyAdversaryAdmissible_authGMWSimWordOfBC 3 hpow,
    authGMWSimWordOfBC_isPPT 1 bcCap_polyTime,
    authGMWSimWordOfBC_isPPT 2 bcCap_polyTime,
    authGMWSimWordOfBC_isPPT 3 hpow,
    isPPT_compSim_authGMWSimWordOfBC 2 bcCap_polyTime
      (steadyAdversaryAdmissible_dummy 2 (authGMWBCRealNetPort 2)),
    isPPT_compSim_singleSlotSim_authGMWSimWordOfBC 1 bcCap_polyTime (multiBCBackPort 1)
      (steadyAdversaryAdmissible_dummy 1 (multiBCNetPort 1)),
    isPPT_compSim_singleSlotSim_authGMWSimWordOfBC 3 bcCap_polyTime (multiBCBackPort 3)
      (steadyAdversaryAdmissible_dummy 3 (multiBCNetPort 3)),
    authGMWWordProtocolOfBC_isPPT 3 hpow,
    fAuthGMWWord_isPPT 1 bcCap_polyTime,
    fAuthGMWWord_isPPT 3 hpow⟩

/-- Pointwise `advantage_authGMWWordOfBC_compSim_le` across `n = 0, 1, 2, 3` and honest, partial,
dishonest-majority, and full corruption sets, plus nontriviality of `authGMWWordErr` at `κ = 20`. -/
example {Q R : Type}
    (A0 : ExecAdversary 0 (AuthGMWInput 0) AuthGMWOutput
      (AuthGMWBCCompNetQ 0) (AuthGMWBCCompNetR 0) Q R)
    (A1 : ExecAdversary 1 (AuthGMWInput 1) AuthGMWOutput
      (AuthGMWBCCompNetQ 1) (AuthGMWBCCompNetR 1) Q R)
    (A2 : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      (AuthGMWBCCompNetQ 2) (AuthGMWBCCompNetR 2) Q R)
    (A3 : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput
      (AuthGMWBCCompNetQ 3) (AuthGMWBCCompNetR 3) Q R)
    (Z0 : Environment 0 (AuthGMWInput 0) AuthGMWOutput Q R)
    (Z1 : Environment 1 (AuthGMWInput 1) AuthGMWOutput Q R)
    (Z2 : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R)
    (Z3 : Environment 3 (AuthGMWInput 3) AuthGMWOutput Q R) (κ : ℕ) (z : List Bool) :
    advantage (authGMWWordProtocolOfBC 0 bcCap) (fAuthGMWWord 0 bcCap).toProtocol A0
        (compSim (authGMWSimWordOfBC 0 bcCap) A0) ∅ Z0 κ z = 0 ∧
      (∀ C ∈ ([∅, {0}] : List (Finset (Fin 1))),
        advantage (authGMWWordProtocolOfBC 1 bcCap) (fAuthGMWWord 1 bcCap).toProtocol A1
          (compSim (authGMWSimWordOfBC 1 bcCap) A1) C Z1 κ z = 0) ∧
      (∀ C ∈ ([∅, {0}, {1}, {0, 1}] : List (Finset (Fin 2))),
        advantage (authGMWWordProtocolOfBC 2 bcCap) (fAuthGMWWord 2 bcCap).toProtocol A2
          (compSim (authGMWSimWordOfBC 2 bcCap) A2) C Z2 κ z ≤
          (bcCap κ : ℝ≥0) * ((C.card * (2 - C.card) * (κ + 5) : ℕ) : ℝ≥0) *
            (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      (∀ C ∈ ([∅, {0}, {0, 1}, {1, 2}, Finset.univ] : List (Finset (Fin 3))),
        advantage (authGMWWordProtocolOfBC 3 bcCap) (fAuthGMWWord 3 bcCap).toProtocol A3
          (compSim (authGMWSimWordOfBC 3 bcCap) A3) C Z3 κ z ≤
          (bcCap κ : ℝ≥0) * ((C.card * (3 - C.card) * (κ + 5) : ℕ) : ℝ≥0) *
            (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      authGMWWordErr 1 bcCap 20 < 1 ∧
      0 < authGMWWordErr 2 bcCap 20 ∧ authGMWWordErr 2 bcCap 20 < 1 ∧
      0 < authGMWWordErr 3 bcCap 20 ∧ authGMWWordErr 3 bcCap 20 < 1 := by
  refine ⟨nonpos_iff_eq_zero.mp (by
      simpa using advantage_authGMWWordOfBC_compSim_le 0 bcCap A0 ∅ Z0 κ z),
    fun C hC => ?_,
    fun C _ => advantage_authGMWWordOfBC_compSim_le 2 bcCap A2 C Z2 κ z,
    fun C _ => advantage_authGMWWordOfBC_compSim_le 3 bcCap A3 C Z3 κ z,
    by norm_num [authGMWWordErr, bcCap], by norm_num [authGMWWordErr, bcCap],
    by norm_num [authGMWWordErr, bcCap], by norm_num [authGMWWordErr, bcCap],
    by norm_num [authGMWWordErr, bcCap]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · exact nonpos_iff_eq_zero.mp (by
      simpa using advantage_authGMWWordOfBC_compSim_le 1 bcCap A1 ∅ Z1 κ z)
  · exact nonpos_iff_eq_zero.mp (by
      simpa using advantage_authGMWWordOfBC_compSim_le 1 bcCap A1 {0} Z1 κ z)

/-- Concrete `ConcreteEmulates` (including superpolynomial `cap κ = 2 ^ κ`) and asymptotic
`EmulatesOn` steps over an arbitrary control port `control` at `n = 1, 2, 3`. -/
example {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (authGMWOfBCRuntimeSource 1 control)
        (authGMWWordRuntimeTarget 1 control) (authGMWWordProtocolOfBC 1 bcCap)
        (fAuthGMWWord 1 bcCap).toProtocol (fun _ b => b) (fun κ _ => authGMWWordErr 1 bcCap κ) ∧
      Computational.ConcreteEmulates (authGMWOfBCRuntimeSource 2 control)
        (authGMWWordRuntimeTarget 2 control) (authGMWWordProtocolOfBC 2 bcCap)
        (fAuthGMWWord 2 bcCap).toProtocol (fun _ b => b) (fun κ _ => authGMWWordErr 2 bcCap κ) ∧
      Computational.ConcreteEmulates (authGMWOfBCRuntimeSource 3 control)
        (authGMWWordRuntimeTarget 3 control) (authGMWWordProtocolOfBC 3 fun κ => 2 ^ κ)
        (fAuthGMWWord 3 fun κ => 2 ^ κ).toProtocol (fun _ b => b)
        (fun κ _ => authGMWWordErr 3 (fun κ => 2 ^ κ) κ) ∧
      Computational.EmulatesOn (authGMWPartyPort 1) control (authGMWOfBCSource 1 control)
        (authGMWWordTarget 1 Q R) (authGMWWordProtocolOfBC 1 bcCap)
        (fAuthGMWWord 1 bcCap).toProtocol ∧
      Computational.EmulatesOn (authGMWPartyPort 2) control (authGMWOfBCSource 2 control)
        (authGMWWordTarget 2 Q R) (authGMWWordProtocolOfBC 2 bcCap)
        (fAuthGMWWord 2 bcCap).toProtocol ∧
      Computational.EmulatesOn (authGMWPartyPort 3) control (authGMWOfBCSource 3 control)
        (authGMWWordTarget 3 Q R) (authGMWWordProtocolOfBC 3 bcCap)
        (fAuthGMWWord 3 bcCap).toProtocol :=
  ⟨authGMWWordOfBC_concreteEmulates_of_syncBarrier 1 bcCap_polyTime control,
    authGMWWordOfBC_concreteEmulates_of_syncBarrier 2 bcCap_polyTime control,
    authGMWWordOfBC_concreteEmulates_of_syncBarrier 3 ComputableInPolyTime.binary_two_pow control,
    authGMWWordOfBC_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier 1 bcCap_polyTime
      bcCap_polynomiallyBounded control,
    authGMWWordOfBC_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier 2 bcCap_polyTime
      bcCap_polynomiallyBounded control,
    authGMWWordOfBC_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier 3 bcCap_polyTime
      bcCap_polynomiallyBounded control⟩

/-- Non-vacuous interactive `(κ, z)`-reading environment: sends party `0` `.openTo κ 0`, schedules
`.step (.startOpen 0 κ 0)` through the adversary, queries party `0` with `.queryOpen κ`, and
combines the reply's presence with `z.headD false` and `!decide (κ = 0)`. -/
private def bcInteractiveEnv (n : ℕ) [NeZero n] :
    Environment n (AuthGMWInput n) AuthGMWOutput (AuthGMWBCRealQ n) (AuthGMWBCRealR n) :=
  fun κ z => do
    let _ ← bcEnvP 0 (.openTo κ 0)
    let _ ← bcEnvO (.step (.startOpen 0 κ 0))
    let o ← bcEnvP 0 (.queryOpen κ)
    pure (o.isSome ^^ z.headD false ^^ !decide (κ = 0))

private theorem bcInteractiveEnv_isPPT (n : ℕ) [NeZero n] :
    (bcInteractiveEnv n).IsPPT (authGMWPartyPort n) (authGMWBCRealNetPort n) := by
  let iE := WordInterface.exec (authGMWPartyPort n) (authGMWBCRealNetPort n)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hw : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encNat := by
    realize_ppt
  have h0 : ComputableInPolyTime (fun _ : EnvParam => (0 : Fin n)) encEnvParam
      (encFinEnum (Fin n)) := .const 0
  have hp1 : ComputableInPolyTime (fun e : EnvParam =>
      (authGMWPartyPort n).query (0, .openTo e.secParam 0)) encEnvParam encBits :=
    (h0.prod (computable_authGMWInput_openTo hw h0)).encoding_comp
  have hnet : ComputableInPolyTime (fun e : EnvParam =>
      (authGMWBCRealNetPort n).query (.inr (.outer (.step (.startOpen 0 e.secParam 0)))))
      encEnvParam encBits :=
    (ComputableInPolyTime.bitsAppend (.const [true, false, false])
      (computable_authGMWNetQ_startOpen h0 hw h0).encoding_comp).of_enc_eq fun _ => rfl
  have hp2 : ComputableInPolyTime (fun e : EnvParam =>
      (authGMWPartyPort n).query (0, .queryOpen e.secParam)) encEnvParam encBits :=
    (h0.prod (computable_authGMWInput_queryOpen hw)).encoding_comp
  have hq1 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ()) hp1 hlim
  have hq2 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ()) hnet hlim
  have hq3 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ()) hp2 hlim
  have _ := (authGMWPartyPort n).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((authGMWPartyPort n).replyDecoder.decode p.2).isSome ^^
        p.1.aux.headD false ^^ !decide (p.1.secParam = 0))
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (hq1.seq (hq2.seq (hq3.bind_with
    (second := fun e u => pure (((authGMWPartyPort n).replyDecoder.decode u).isSome ^^
      e.aux.headD false ^^ !decide (e.secParam = 0))) hfin.isOraclePPTOn))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [bcInteractiveEnv, bcEnvP, bcEnvO, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
      WordInterface.lowerQuery, bind_map_left, iE, WordInterface.exec, WordInterface.sum,
      WordInterface.net, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

/-- `bcInteractiveEnv` genuinely depends on both `κ` and `z` in `UC.exec` at `n = 2, C = ∅`. -/
example :
    (exec (authGMWWordProtocolOfBC 2 bcCap) (dummyAdversary 2 _ _) ∅
        (bcInteractiveEnv 2) 0 []).eval = PMF.pure false ∧
      (exec (authGMWWordProtocolOfBC 2 bcCap) (dummyAdversary 2 _ _) ∅
        (bcInteractiveEnv 2) 0 [true]).eval = PMF.pure true ∧
      (exec (authGMWWordProtocolOfBC 2 bcCap) (dummyAdversary 2 _ _) ∅
        (bcInteractiveEnv 2) 1 []).eval = PMF.pure true := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [eval_exec_bc_eq_idealSub, exec_dummyAdversary]
  · exact (congrArg ProbComp.eval (rfl : _ = pure false)).trans (ProbComp.eval_pure false)
  · exact (congrArg ProbComp.eval (rfl : _ = pure true)).trans (ProbComp.eval_pure true)
  · exact (congrArg ProbComp.eval (rfl : _ = pure true)).trans (ProbComp.eval_pure true)

private theorem authGMWOfBC_closeout (n : ℕ) [NeZero n] (C : Finset (Fin n))
    (hlt : authGMWWordErr n bcCap 20 < 1) :
    let port := authGMWBCRealNetPort n
    let D := dummyAdversary n (AuthGMWBCRealQ n) (AuthGMWBCRealR n)
    let SD := authGMWSimWordOfBC n bcCap
    let Z := bcInteractiveEnv n
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (authGMWOfBCSource n port).Tests (authGMWPartyPort n) port D C Z ∧
      Crypto.Negligible (fun κ => Crypto.Game.advantage
        (Computational.sampled (exec (authGMWWordProtocolOfBC n bcCap) D C Z) draw κ)
        (Computational.sampled (exec (fAuthGMWWord n bcCap).toProtocol SD C Z) draw κ)) ∧
      Crypto.Negligible (fun κ => Crypto.Game.advantage
        (Computational.sampled (exec (authGMWWordProtocolOfBC n bcCap) D C Z) draw κ)
        (Computational.sampled (exec (fAuthGMWWord n bcCap).toProtocol (compSim SD D) C Z)
          draw κ)) ∧
      ∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        (∀ κ, (authGMWOfBCRuntimeSource n port).tester κ (budget κ) D C Z draw) ∧
        Crypto.Game.advantage
          (Computational.sampled (exec (authGMWWordProtocolOfBC n bcCap) D C Z) draw 20)
          (Computational.sampled (exec (fAuthGMWWord n bcCap).toProtocol (compSim SD D) C Z)
            draw 20) < 1 := by
  intro port D SD Z draw
  have hD := authGMWOfBCSource_eligible_dummy n
  have hZ := bcInteractiveEnv_isPPT n
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  obtain ⟨budget, hbudget, hrc, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  have hcw := authGMWWordOfBC_concreteWitness_of_syncBarrier n bcCap_polyTime port hD
  have hdw := authGMWWordOfBCDummyWitness_of_syncBarrier n bcCap_polyTime bcCap_polynomiallyBounded
  have hw := authGMWWordOfBCWitness_of_syncBarrier n bcCap_polyTime bcCap_polynomiallyBounded
    port hD
  have htest : ∀ κ, (authGMWOfBCRuntimeSource n port).tester κ (budget κ) D C Z draw :=
    fun κ => ⟨trivial, hrc κ, hrun κ⟩
  exact ⟨⟨hZ, trivial⟩, hdw.close C Z ⟨hZ, trivial⟩ draw hdraw,
    hw.close C Z ⟨hZ, trivial⟩ draw hdraw,
    budget, hbudget, htest, (hcw.bound 20 (budget 20) C Z draw (htest 20)).trans_lt hlt⟩

/-- End-to-end concrete `RuntimeBudget` and asymptotic `Negligible` closeouts with
`bcInteractiveEnv` and the scaling sampler `fun κ => pure (encUnary κ)` across `n = 1, 2, 3` and
honest, partial, dishonest-majority, and all-corrupt subsets. -/
example :
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (∀ C ∈ ([∅, {0}] : List (Finset (Fin 1))),
      Crypto.Negligible (fun κ => Crypto.Game.advantage
        (Computational.sampled (exec (authGMWWordProtocolOfBC 1 bcCap)
          (dummyAdversary 1 _ _) C (bcInteractiveEnv 1)) draw κ)
        (Computational.sampled (exec (fAuthGMWWord 1 bcCap).toProtocol
          (authGMWSimWordOfBC 1 bcCap) C (bcInteractiveEnv 1)) draw κ))) ∧
      (∀ C ∈ ([∅, {0}, {0, 1}] : List (Finset (Fin 2))),
        Crypto.Negligible (fun κ => Crypto.Game.advantage
          (Computational.sampled (exec (authGMWWordProtocolOfBC 2 bcCap)
            (dummyAdversary 2 _ _) C (bcInteractiveEnv 2)) draw κ)
          (Computational.sampled (exec (fAuthGMWWord 2 bcCap).toProtocol
            (compSim (authGMWSimWordOfBC 2 bcCap) (dummyAdversary 2 _ _)) C
            (bcInteractiveEnv 2)) draw κ))) ∧
      (∀ C ∈ ([∅, {0}, {0, 1}, Finset.univ] : List (Finset (Fin 3))),
        ∃ b : ℕ → Computational.RuntimeBudget,
          Computational.RuntimeBudget.IsPolynomial b ∧
          (∀ κ, (authGMWOfBCRuntimeSource 3 (authGMWBCRealNetPort 3)).tester κ (b κ)
            (dummyAdversary 3 _ _) C (bcInteractiveEnv 3) draw) ∧
          Crypto.Game.advantage
            (Computational.sampled (exec (authGMWWordProtocolOfBC 3 bcCap)
              (dummyAdversary 3 _ _) C (bcInteractiveEnv 3)) draw 20)
            (Computational.sampled (exec (fAuthGMWWord 3 bcCap).toProtocol
              (compSim (authGMWSimWordOfBC 3 bcCap) (dummyAdversary 3 _ _)) C
              (bcInteractiveEnv 3)) draw 20) < 1) := by
  have h1 : authGMWWordErr 1 bcCap 20 < 1 := by norm_num [authGMWWordErr, bcCap]
  have h2 : authGMWWordErr 2 bcCap 20 < 1 := by norm_num [authGMWWordErr, bcCap]
  have h3 : authGMWWordErr 3 bcCap 20 < 1 := by norm_num [authGMWWordErr, bcCap]
  exact ⟨fun C _ => (authGMWOfBC_closeout 1 C h1).2.1,
    fun C _ => (authGMWOfBC_closeout 2 C h2).2.2.1,
    fun C _ => (authGMWOfBC_closeout 3 C h3).2.2.2⟩

/-- Stateless broken protocol that answers every party input with `some (.opened true)`. -/
private def brokenAuthGMWProto :
    Protocol 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWBCCompNetQ 3) (AuthGMWBCCompNetR 3) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl _ => fun _ => pure (some (.opened true), ())
      | .inr _ => fun _ => pure (.inl .ack, ()) }

/-- Single-query environment asking honest party `0` for `queryOpen 0` and returning `isSome`. -/
private def bcQueryOpenEnv :
    Environment 3 (AuthGMWInput 3) AuthGMWOutput (AuthGMWBCRealQ 3) (AuthGMWBCRealR 3) :=
  fun _ _ => do
    let o ← bcEnvP 0 (.queryOpen 0)
    pure o.isSome

private theorem bcQueryOpenEnv_isPPT :
    bcQueryOpenEnv.IsPPT (authGMWPartyPort 3) (authGMWBCRealNetPort 3) := by
  let iE := WordInterface.exec (authGMWPartyPort 3) (authGMWBCRealNetPort 3)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hq := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (ComputableInPolyTime.const ((authGMWPartyPort 3).query (0, .queryOpen 0))) hlim
  have _ := (authGMWPartyPort 3).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((authGMWPartyPort 3).replyDecoder.decode p.2).isSome)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (hq.bind_with
    (second := fun _ u => pure ((authGMWPartyPort 3).replyDecoder.decode u).isSome)
    hfin.isOraclePPTOn).congr fun _ _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [bcQueryOpenEnv, bcEnvP, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.elim_inl]
    rfl

/-- Negative witness confirming non-triviality of `Computational.EmulatesOn`: a single honest
`queryOpen 0` call at `C = {1, 2}` distinguishes `brokenAuthGMWProto` from
`(fAuthGMWWord 3 bcCap).toProtocol` with advantage `1` against every simulator `S` (without ever
activating `S`). -/
example :
    ¬ Computational.EmulatesOn (authGMWPartyPort 3) (authGMWBCRealNetPort 3)
        (authGMWOfBCSource 3 (authGMWBCRealNetPort 3))
        (authGMWWordTarget 3 (AuthGMWBCRealQ 3) (AuthGMWBCRealR 3))
        brokenAuthGMWProto (fAuthGMWWord 3 bcCap).toProtocol := by
  intro hem
  obtain ⟨S, hw⟩ := hem (dummyAdversary 3 _ _) (authGMWOfBCSource_eligible_dummy 3)
  let Z := bcQueryOpenEnv
  let draw : Computational.Sampler := fun _ => pure []
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  have hneg := hw.close {1, 2} Z ⟨bcQueryOpenEnv_isPPT, trivial⟩ draw hdraw
  have h0 : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  have hone : ∀ κ, Crypto.Game.advantage
      (Computational.sampled (exec brokenAuthGMWProto (dummyAdversary 3 _ _) {1, 2} Z) draw κ)
      (Computational.sampled (exec (fAuthGMWWord 3 bcCap).toProtocol S {1, 2} Z) draw κ) = 1 := by
    intro κ
    have hreal : (exec brokenAuthGMWProto (dummyAdversary 3 _ _) {1, 2} Z κ []).eval =
        PMF.pure true := by
      rw [exec_dummyAdversary]
      exact (congrArg ProbComp.eval (rfl : _ = pure true)).trans (ProbComp.eval_pure true)
    have hideal : (exec (fAuthGMWWord 3 bcCap).toProtocol S {1, 2} Z κ []).eval =
        PMF.pure false := by
      rw [eval_exec_fAuthGMWWord_eq, exec, Machine.eval_run_eq_bind_closeEval]
      let sF₀ : AuthGMWState 3 :=
        { cap := bcCap κ, canAbort := decide ({1, 2} : Finset (Fin 3)).Nonempty }
      let M := execMachine (fAuthGMW 3 bcCap).toProtocol S κ {1, 2}
      have hstep : ∀ sS : (S κ {1, 2}).State,
          (Machine.closeEval (M.runFrom (Z κ []) (sS, sF₀))).map Prod.fst =
            PMF.pure false := fun sS => by
        have hq : Machine.closeEval ((M.handle (.inl (0, .queryOpen 0))).run (sS, sF₀)) =
            PMF.pure (none, (sS, sF₀)) := by
          refine (congrArg Machine.closeEval (execMachine_handle_inl_of_notMem
            (fAuthGMW 3 bcCap).toProtocol S κ {1, 2} h0 (.queryOpen 0) (sS, sF₀))).trans ?_
          refine (Machine.closeEval_map _ _).trans ?_
          refine (congrArg (PMF.map _) ((Machine.closeEval_sample _).trans
            (ProbComp.eval_pure _))).trans ((PMF.pure_map _ _).trans ?_)
          have hon : sF₀.onInput 0 (.queryOpen 0) = (none, sF₀) := by
            simp [sF₀, AuthGMWState.onInput]
          exact congrArg (fun p => PMF.pure (p.1, (sS, p.2))) hon
        refine (congrArg (PMF.map Prod.fst) ((Machine.closeEval_runFrom_bind M _ _ _).trans
          ((congrArg (fun p => PMF.bind p _) ((congrArg Machine.closeEval
            (Machine.runFrom_query M (.inl (0, .queryOpen 0)) (sS, sF₀))).trans hq)).trans
              ((PMF.pure_bind _ _).trans (Machine.closeEval_pure _))))).trans (PMF.pure_map _ _)
      have hinit : M.init.eval = (S κ {1, 2}).init.eval.map fun sS => (sS, sF₀) := by
        change ((S κ {1, 2}).init >>= fun sS => pure (sS, sF₀)).eval = _
        rw [ProbComp.eval_bind, ← PMF.bind_pure_comp]
        exact congrArg (PMF.bind _) (funext fun _ => ProbComp.eval_pure _)
      refine ((congrArg (fun p : PMF M.State =>
        p.bind fun s => (Machine.closeEval (M.runFrom (Z κ []) s)).map Prod.fst) hinit).trans
          (PMF.bind_map _ _ _)).trans ?_
      exact (congrArg (PMF.bind _) (funext hstep)).trans (PMF.bind_const _ _)
    simp only [Computational.sampled, draw, ProbComp.eval_pure, PMF.pure_bind, hreal, hideal]
    simp [Crypto.Game.succProbability]
  simp only [hone] at hneg
  exact Crypto.not_negligible_const one_ne_zero hneg

/-- Additional negative and separation witnesses: (1) `RelayInv.init` and `RelayInv.broadcast` hold
while an unbroadcast entry in an honest party's view violates `RelayInv`;
(2) `authGMWOfBCRuntimeSource` rejects zero-state `RuntimeBudget`s; (3) at `cap κ = 2 ^ κ`,
`authGMWWordErr 3 (2 ^ ·) κ ≥ 15` is not `Negligible`, showing why the asymptotic theorems require
`PolynomiallyBounded cap` to conclude negligibility from this concrete bound. -/
example {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput
      (AuthGMWBCCompNetQ 3) (AuthGMWBCCompNetR 3) Q R)
    (C : Finset (Fin 3)) (Z : Environment 3 (AuthGMWInput 3) AuthGMWOutput Q R)
    (draw : Computational.Sampler) :
    let bc₀ := MultiBCState.init (authGMWBCCap 3 bcCap 1) 1 {0, 1}
    let s₀ : AuthGMWBCRelayState 3 := { bc := bc₀ }
    let sBad : AuthGMWBCRelayState 3 :=
      { bc := bc₀, view := Function.update (fun _ => {}) 2 { syncChallenge := [(sk3, true)] } }
    RelayInv bcCap 1 {0, 1} (relayBroadcast {0, 1} (.inl (0, (⟨0, 0⟩, .broadcast [true]))) s₀).2
        {} (initSub bcCap 1 {0, 1}) ∧
      ¬ RelayInv bcCap 1 {0, 1} sBad {} (initSub bcCap 1 {0, 1}) ∧
      ¬ (authGMWOfBCRuntimeSource 3 control).tester 0
        ⟨{ tapes := 1, states := 0, steps := 1 }, { tapes := 1, states := 1, steps := 1 }, 0, 0⟩
        A C Z draw ∧
      ¬ Crypto.Negligible (authGMWWordErr 3 (fun κ => 2 ^ κ)) := by
  intro bc₀ s₀ sBad
  refine ⟨(RelayInv.init bcCap 1 {0, 1}).broadcast _, fun hbad => ?_,
    fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun, fun hneg => ?_⟩
  · have hv := (hbad.view.entry 2 (by decide) (.syncChallenge sk3) true (by decide)).2.2
    rw [agreedBit_init] at hv
    cases hv
  · refine Crypto.not_negligible_const (c := 15) (by norm_num) (negligible_of_le hneg fun κ => ?_)
    have hpow : ((2 : ℝ≥0) ^ κ) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) = (2 : ℝ≥0)⁻¹ := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    have hκ : (30 : ℝ≥0) ≤ ((3 * (3 - 1) * (κ + 5) : ℕ) : ℝ≥0) := by
      exact_mod_cast (by omega : 30 ≤ 3 * (3 - 1) * (κ + 5))
    calc (15 : ℝ≥0) = 30 * (2 : ℝ≥0)⁻¹ := by norm_num
      _ ≤ ((3 * (3 - 1) * (κ + 5) : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ κ * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
        rw [hpow]
        exact mul_le_mul_of_nonneg_right hκ zero_le
      _ = authGMWWordErr 3 (fun κ => 2 ^ κ) κ := by
        dsimp only [authGMWWordErr]
        push_cast
        ring

end CslibFrontierTests.Crypto.UCAuthGMWWordOfBC

namespace CslibFrontierTests.Crypto.UCAuthGMWWordOfBCExecCut

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open UCAuthGMWWordOfBC (bcCap bcCap_polyTime bcCap_polynomiallyBounded bcInteractiveEnv
  bcInteractiveEnv_isPPT)
open UCMultiHComExecCut (bitsPort)

/-! ### Interactive environment cost and positive non-vacuity (`n = 1, 2, 3`, arbitrary `C`) -/

private theorem bcInteractiveEnv_cost (n : ℕ) [NeZero n] :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) (authGMWBCRealNetPort n)).requestCost
        (bcInteractiveEnv n κ z) (B (κ, z)) := by
  have hw : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
      (encProd encUnary encBits) encNat := by realize_ppt
  have h0 : ComputableInPolyTime (fun _ : ℕ × List Bool => (0 : Fin n))
      (encProd encUnary encBits) (encFinEnum (Fin n)) := .const 0
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool =>
      (authGMWPartyPort n).query (0, .openTo p.1 0)) (encProd encUnary encBits) encBits :=
    (h0.prod (computable_authGMWInput_openTo hw h0)).encoding_comp
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool =>
      (authGMWBCRealNetPort n).query (.inr (.outer (.step (.startOpen 0 p.1 0)))))
      (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.bitsAppend (.const [true, false, false])
      (computable_authGMWNetQ_startOpen h0 hw h0).encoding_comp).of_enc_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool =>
      (authGMWPartyPort n).query (0, .queryOpen p.1)) (encProd encUnary encBits) encBits :=
    (h0.prod (computable_authGMWInput_queryOpen hw)).encoding_comp
  exact ⟨fun p =>
      ((authGMWPartyPort n).query (0, .openTo p.1 0)).length + 1 +
      (((authGMWBCRealNetPort n).query (.inr (.outer (.step (.startOpen 0 p.1 0))))).length + 1 +
      (((authGMWPartyPort n).query (0, .queryOpen p.1)).length + 1 + 0)),
    by realize_ppt, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- `bcInteractiveEnv n` has genuinely scaling (non-constant) request cost: its `.openTo κ 0`
query grows with `(encNat κ).length`, exceeding every constant `B` at `κ = 2 ^ B`. -/
example (n : ℕ) [NeZero n] :
    ¬ ∃ B : ℕ, ∀ κ z, OracleComp.IsCostBounded
      (WordInterface.exec (authGMWPartyPort n) (authGMWBCRealNetPort n)).requestCost
      (bcInteractiveEnv n κ z) B := by
  rintro ⟨B, hB⟩
  have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp (hB (2 ^ B) [])).1
  have hlen := length_authGMWPartyPort_query_openTo_le n 0 (2 ^ B) 0
  have hpow : (encNat (2 ^ B)).length = B + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_pow]
  change ((authGMWPartyPort n).query (0, .openTo (2 ^ B) 0)).length + 1 ≤ B at h1
  omega

/-- Polymorphic interactive environment: sends party `0` `.openTo κ 0`, sends a fixed control query
`q` through the adversary, and polls `.queryOpen κ`, combining with `z.headD false`. -/
private def bcCtrlEnvOn (n : ℕ) [NeZero n] {Q R : Type} (q : Q) :
    Environment n (AuthGMWInput n) AuthGMWOutput Q R := fun κ z => do
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ _ _) (.inl (0, .openTo κ 0))
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ _ _) (.inr q)
  let o ← ProbOracleComp.query (spec := execSpec n _ _ _ _) (.inl (0, .queryOpen κ))
  pure (o.isSome ^^ z.headD false)

private theorem bcCtrlEnvOn_isPPT (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R)
    (q : Q) : (bcCtrlEnvOn n (R := R) q).IsPPT (authGMWPartyPort n) control := by
  let iE := WordInterface.exec (authGMWPartyPort n) control
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hw : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encNat := by
    realize_ppt
  have h0 : ComputableInPolyTime (fun _ : EnvParam => (0 : Fin n)) encEnvParam
      (encFinEnum (Fin n)) := .const 0
  have hp1 : ComputableInPolyTime (fun e : EnvParam =>
      (authGMWPartyPort n).query (0, .openTo e.secParam 0)) encEnvParam encBits :=
    (h0.prod (computable_authGMWInput_openTo hw h0)).encoding_comp
  have hp2 : ComputableInPolyTime (fun e : EnvParam =>
      (authGMWPartyPort n).query (0, .queryOpen e.secParam)) encEnvParam encBits :=
    (h0.prod (computable_authGMWInput_queryOpen hw)).encoding_comp
  have hq1 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ()) hp1 hlim
  have hq2 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (control.query q)) hlim
  have hq3 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ()) hp2 hlim
  have _ := (authGMWPartyPort n).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((authGMWPartyPort n).replyDecoder.decode p.2).isSome ^^ p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (hq1.seq (hq2.seq (hq3.bind_with
    (second := fun e u => pure (((authGMWPartyPort n).replyDecoder.decode u).isSome ^^
      e.aux.headD false)) hfin.isOraclePPTOn))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [bcCtrlEnvOn, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem bcCtrlEnvOn_cost (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R)
    (q : Q) :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost
        (bcCtrlEnvOn n (R := R) q κ z) (B (κ, z)) := by
  have hw : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
      (encProd encUnary encBits) encNat := by realize_ppt
  have h0 : ComputableInPolyTime (fun _ : ℕ × List Bool => (0 : Fin n))
      (encProd encUnary encBits) (encFinEnum (Fin n)) := .const 0
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool =>
      (authGMWPartyPort n).query (0, .openTo p.1 0)) (encProd encUnary encBits) encBits :=
    (h0.prod (computable_authGMWInput_openTo hw h0)).encoding_comp
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool =>
      (authGMWPartyPort n).query (0, .queryOpen p.1)) (encProd encUnary encBits) encBits :=
    (h0.prod (computable_authGMWInput_queryOpen hw)).encoding_comp
  exact ⟨fun p =>
      ((authGMWPartyPort n).query (0, .openTo p.1 0)).length + 1 +
      (((control.query q).length + 1) +
      (((authGMWPartyPort n).query (0, .queryOpen p.1)).length + 1 + 0)),
    by realize_ppt, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

private theorem execCut_positive_all (n : ℕ) [NeZero n] (C : Finset (Fin n)) :
    let port := authGMWBCRealNetPort n
    let D := dummyAdversary n (AuthGMWBCRealQ n) (AuthGMWBCRealR n)
    let SD := authGMWSimWordOfBC n bcCap
    let Z := bcInteractiveEnv n
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (authGMWWordOfBCExecCutSource n port).Eligible port D ∧
    (authGMWWordOfBCExecCutSource n port).Tests (authGMWPartyPort n) port D C Z ∧
    (authGMWExecCutTarget n bcCap port).Tests (authGMWPartyPort n) port SD C Z ∧
    (authGMWExecCutTarget n bcCap port).Tests (authGMWPartyPort n) port (compSim SD D) C Z ∧
    Computational.ExecCap (authGMWPartyPort n) (authGMWBCCompNetPort n) port
      (authGMWWordProtocolOfBC n bcCap) D C Z ∧
    IsPPT encBool (fun κ z => exec (fAuthGMWWord n bcCap).toProtocol SD C Z κ z) ∧
    IsPPT encBool (fun κ z => exec (fAuthGMWWord n bcCap).toProtocol (compSim SD D) C Z κ z) ∧
    IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfBC n bcCap) D C Z κ z) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (authGMWWordProtocolOfBC n bcCap) D C Z) draw κ)
      (Computational.sampled (exec (fAuthGMWWord n bcCap).toProtocol SD C Z) draw κ)) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (authGMWWordProtocolOfBC n bcCap) D C Z) draw κ)
      (Computational.sampled (exec (fAuthGMWWord n bcCap).toProtocol (compSim SD D) C Z)
        draw κ)) := by
  intro port D SD Z draw
  have hD : (authGMWWordOfBCExecCutSource n port).Eligible port D :=
    authGMWOfBCSource_eligible_dummy n
  have hZ : (authGMWWordOfBCExecCutSource n port).Tests (authGMWPartyPort n) port D C Z :=
    ⟨bcInteractiveEnv_isPPT n, bcInteractiveEnv_cost n⟩
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  have hdw := authGMWWordOfBC_execCut_dummy_witness_of_syncBarrier n bcCap_polyTime
    bcCap_polynomiallyBounded
  have haw := authGMWWordOfBC_execCut_admissible_witness_of_syncBarrier n bcCap_polyTime
    bcCap_polynomiallyBounded port hD
  exact ⟨hD, hZ, hdw.carry C Z hZ, haw.carry C Z hZ,
    execCap_authGMWWordProtocolOfBC_of_cost n bcCap_polyTime hD.1 hD.2.requestCostBounded C Z hZ.2,
    hdw.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex (authGMWInputPort n))
      (fAuthGMWWord_isPPT n bcCap_polyTime).toProtocol hZ,
    isPPT_ideal_exec_authGMWWordOfBC_execCut n bcCap_polyTime hD.1 hD.2.requestCostBounded C hZ.1
      hZ.2,
    isPPT_real_exec_authGMWWordOfBC_execCut n bcCap_polyTime hD.1 hD.2.requestCostBounded C hZ.1
      hZ.2,
    hdw.close C Z hZ draw hdraw, haw.close C Z hZ draw hdraw⟩

/-- Positive non-vacuity across `n = 1` (unconditionally, including `C = ∅` with `bcCap κ ≥ 1`),
`n = 2`, and `n = 3` for every static corruption set `C`, plus polymorphic `EmulatesOn` at both
`bcCap` and the `cap = fun _ => 0` boundary. -/
example (C1 : Finset (Fin 1)) (C2 : Finset (Fin 2)) (C3 : Finset (Fin 3)) {Q R : Type}
    (control : WordPort Q R) :
    (authGMWExecCutTarget 1 bcCap (authGMWBCRealNetPort 1)).Tests (authGMWPartyPort 1)
        (authGMWBCRealNetPort 1) (authGMWSimWordOfBC 1 bcCap) C1 (bcInteractiveEnv 1) ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord 1 bcCap).toProtocol
        (compSim (authGMWSimWordOfBC 1 bcCap) (dummyAdversary 1 _ _)) C1
        (bcInteractiveEnv 1) κ z) ∧
      IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfBC 2 bcCap)
        (dummyAdversary 2 _ _) C2 (bcInteractiveEnv 2) κ z) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (authGMWWordProtocolOfBC 3 bcCap)
          (dummyAdversary 3 _ _) C3 (bcInteractiveEnv 3)) (fun k => pure (encUnary k)) κ)
        (Computational.sampled (exec (fAuthGMWWord 3 bcCap).toProtocol
          (compSim (authGMWSimWordOfBC 3 bcCap) (dummyAdversary 3 _ _)) C3
          (bcInteractiveEnv 3)) (fun k => pure (encUnary k)) κ)) ∧
      Computational.EmulatesOn (authGMWPartyPort 1) control (authGMWWordOfBCExecCutSource 1 control)
        (authGMWExecCutTarget 1 bcCap control) (authGMWWordProtocolOfBC 1 bcCap)
        (fAuthGMWWord 1 bcCap).toProtocol ∧
      Computational.EmulatesOn (authGMWPartyPort 1) control (authGMWWordOfBCExecCutSource 1 control)
        (authGMWExecCutTarget 1 (fun _ => 0) control) (authGMWWordProtocolOfBC 1 fun _ => 0)
        (fAuthGMWWord 1 fun _ => 0).toProtocol ∧
      Computational.EmulatesOn (authGMWPartyPort 3) control (authGMWWordOfBCExecCutSource 3 control)
        (authGMWExecCutTarget 3 bcCap control) (authGMWWordProtocolOfBC 3 bcCap)
        (fAuthGMWWord 3 bcCap).toProtocol ∧
      Computational.EmulatesOn (authGMWPartyPort 3) control (authGMWWordOfBCExecCutSource 3 control)
        (authGMWExecCutTarget 3 (fun _ => 0) control) (authGMWWordProtocolOfBC 3 fun _ => 0)
        (fAuthGMWWord 3 fun _ => 0).toProtocol := by
  have h1 := execCut_positive_all 1 C1
  have h2 := execCut_positive_all 2 C2
  have h3 := execCut_positive_all 3 C3
  have hzero : ComputableInPolyTime (fun _ : ℕ => 0) encUnary encNat := .const 0
  have hzeroP : PolynomiallyBounded (fun _ : ℕ => 0) := by fun_prop
  exact ⟨h1.2.2.1, h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.2,
    authGMWWordOfBC_emulatesOn_execCut_admissible_of_syncBarrier 1 bcCap_polyTime
      bcCap_polynomiallyBounded control,
    authGMWWordOfBC_emulatesOn_execCut_admissible_of_syncBarrier 1 hzero hzeroP control,
    authGMWWordOfBC_emulatesOn_execCut_admissible_of_syncBarrier 3 bcCap_polyTime
      bcCap_polynomiallyBounded control,
    authGMWWordOfBC_emulatesOn_execCut_admissible_of_syncBarrier 3 hzero hzeroP control⟩

/-- Scaling schedules: re-exported ideal-side caps hold for doubly exponential `2 ^ (2 ^ κ)` with no
computability or growth premise, while real-side `ExecCap` and both closed `IsPPT` output laws hold
at super-polynomial `cap κ = 2 ^ κ` without `PolynomiallyBounded cap`. -/
example (n : ℕ) [NeZero n] (C : Finset (Fin n)) :
    let towerCap : ℕ → ℕ := fun κ => 2 ^ (2 ^ κ)
    let expCap : ℕ → ℕ := fun κ => 2 ^ κ
    let port := authGMWBCRealNetPort n
    let D := dummyAdversary n (AuthGMWBCRealQ n) (AuthGMWBCRealR n)
    let Z := bcInteractiveEnv n
    Computational.ProtocolCap (authGMWPartyPort n) (authGMWBackPort n)
        (fAuthGMWWord n towerCap).toProtocol (authGMWSimWordOfBC n expCap) C Z ∧
      Computational.ExecCap (authGMWPartyPort n) (authGMWBackPort n) port
        (fAuthGMWWord n towerCap).toProtocol (authGMWSimWordOfBC n expCap) C Z ∧
      ((authGMWExecCutTarget n towerCap port).Tests (authGMWPartyPort n) port
          (authGMWSimWordOfBC n expCap) C Z ↔
        Z.IsPPT (authGMWPartyPort n) port ∧
          Computational.AdversaryCap (authGMWPartyPort n) (authGMWIdealNetPort n) port
            (authGMWSimWordOfBC n expCap) C Z) ∧
      Computational.ExecCap (authGMWPartyPort n) (authGMWBCCompNetPort n) port
        (authGMWWordProtocolOfBC n expCap) D C Z ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord n expCap).toProtocol
        (compSim (authGMWSimWordOfBC n expCap) D) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfBC n expCap) D C Z κ z) := by
  intro towerCap expCap port D Z
  have hexp : ComputableInPolyTime expCap encUnary encNat := ComputableInPolyTime.binary_two_pow
  have hD := authGMWOfBCSource_eligible_dummy n
  exact ⟨protocolCap_fAuthGMWWord n towerCap _ C Z,
    execCap_fAuthGMWWord_of_cost n towerCap (authGMWSimWordOfBC_isPPT n hexp) C Z
      (bcInteractiveEnv_cost n),
    tests_authGMWExecCutTarget_iff n towerCap port _ C Z,
    execCap_authGMWWordProtocolOfBC_of_cost n hexp hD.1 hD.2.requestCostBounded C Z
      (bcInteractiveEnv_cost n),
    isPPT_ideal_exec_authGMWWordOfBC_execCut n hexp hD.1 hD.2.requestCostBounded C
      (bcInteractiveEnv_isPPT n) (bcInteractiveEnv_cost n),
    isPPT_real_exec_authGMWWordOfBC_execCut n hexp hD.1 hD.2.requestCostBounded C
      (bcInteractiveEnv_isPPT n) (bcInteractiveEnv_cost n)⟩

/-! ### Concrete non-steady adversary witness (`stashAdv`) -/

/-- Stateful adversary that returns its previously stored word and retains the encoded network reply
to a fixed query `q` across activations. -/
private def bcStashAdv {n : ℕ} {Q R : Type} (net : WordPort Q R) (q : Q) :
    Adversary n (List Bool) (List Bool) Q R := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => (fun r => (s, net.reply r)) <$> queryNet q }

private theorem bcStashAdv_isPPT {n : ℕ} {Q R : Type} (net : WordPort Q R) (q : Q) :
    (bcStashAdv (n := n) net q).IsPPT net bitsPort := by
  let iN := WordInterface.net net
  let EArg := encHandlerCall (encPPTParam n) (encFinite (WordInterface.net bitsPort).Channel)
    encBits
  obtain ⟨bound, hbound, hle⟩ := iN.exists_polyBounded_reply_take (n := n)
  have hq := iN.isOraclePPTOn_lowerWith_query (input := EArg) (query := fun _ => q)
    (limit := fun x => x.1.replyBound) (.const _) (.const _) (by
      unfold EArg encHandlerCall
      fun_prop)
  refine ⟨{ codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
            init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
            handle := (hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt)).of_eq fun x => ?_
            normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
            growth := fun p _ => bound p
            growth_poly := hbound.comp
              (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length
            preserve := fun p req s y hy => ?_ }⟩
  · dsimp only [wordHandle, bcStashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map, Functor.map_map]
    rfl
  · dsimp only [wordHandle, bcStashAdv, StateT.run] at hy
    rw [ProbOracleComp.lowerWith_map, Functor.map_map] at hy
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q hr
    have hb := hle p q u
    rw [List.take_of_length_le hu] at hb
    exact hb.trans (Nat.le_add_left _ _)

private theorem bcStashAdv_cost {n : ℕ} {Q R : Type} (net : WordPort Q R) (q : Q) :
    AdversaryRequestCostBounded net bitsPort (bcStashAdv (n := n) net q) :=
  ⟨fun _ _ => (net.query q).length + 1, .const _, fun _ _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩

private theorem not_steady_bcStashAdv {n : ℕ} {Q R : Type} (net : WordPort Q R) (q : Q)
    {r : ℕ → R} (hr : Function.Injective r) :
    ¬ SteadyAdversaryAdmissible net bitsPort (bcStashAdv (n := n) net q) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let s₀ : (bcStashAdv (n := n) net q 0 ∅).State := ([] : List Bool)
  let st (k : ℕ) : (bcStashAdv (n := n) net q 0 ∅).State := net.reply (r k)
  let req : (WordInterface.net bitsPort).Channel × List Bool := ((), [])
  refine Set.infinite_of_injective_forall_mem (f := fun k => (cert.codec 0 ∅).enc (st k))
    (fun a b h => hr (net.reply.injective ((cert.codec 0 ∅).enc.injective h))) (fun k => ?_)
    (List.finite_length_le Bool (((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ []))
  let cap := (net.reply (r k)).length
  have hmem : (encBits [], (cert.codec 0 ∅).enc (st k)) ∈ OracleComp.support
      (wordHandle (bcStashAdv (n := n) net q) (WordInterface.net net) (WordInterface.net bitsPort)
        cert.codec ⟨0, cap, ∅⟩ req ((cert.codec 0 ∅).enc s₀)) := by
    rw [wordHandle, WordCodec.decode_enc]
    dsimp only [bcStashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨r k,
      (WordInterface.net net).mem_support_lowerWith_query q (r k) cap le_rfl, rfl⟩
  exact (cert.preserve ⟨0, cap, ∅⟩ req s₀ _ hmem).trans
    (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ cap []) _)

private theorem stashAdv_witness (n : ℕ) [NeZero n] (C : Finset (Fin n)) {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    let port := authGMWBCRealNetPort n
    let slot1 : Fin (pairCount n + 2) := (0 : Fin (pairCount n + 1)).succ
    let A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
        (AuthGMWBCCompNetQ n) (AuthGMWBCCompNetR n) (List Bool) (List Bool) :=
      bcStashAdv port (.inr (.sub slot1 (.inl (0, .queryCommit 0 0))))
    let Z : Environment n (AuthGMWInput n) AuthGMWOutput (List Bool) (List Bool) :=
      bcCtrlEnvOn n [true]
    ¬ SteadyAdversaryAdmissible port bitsPort A ∧
      ¬ (authGMWWordOfBCExecCutSource n bitsPort).Eligible bitsPort A ∧
      Computational.ExecCap (authGMWPartyPort n) (authGMWBCCompNetPort n) bitsPort
        (authGMWWordProtocolOfBC n cap) A C Z ∧
      Computational.ExecCap (authGMWPartyPort n) (authGMWBackPort n) bitsPort
        (fAuthGMWWord n cap).toProtocol (compSim (authGMWSimWordOfBC n cap) A) C Z ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord n cap).toProtocol
        (compSim (authGMWSimWordOfBC n cap) A) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfBC n cap) A C Z κ z) := by
  intro port slot1 A Z
  have hnot : ¬ SteadyAdversaryAdmissible port bitsPort A :=
    not_steady_bcStashAdv port _
      (r := fun k => .inr (.inr ⟨slot1, .inl (some (.committed 0 k))⟩)) fun a b h => by
        have h1 := Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h))
        have h2 := eq_of_heq h1.2
        exact (MultiHComOutput.committed.inj (Option.some.inj (Sum.inl.inj h2))).2
  have hA : A.IsPPT port bitsPort := bcStashAdv_isPPT port _
  have hAcost : AdversaryRequestCostBounded port bitsPort A := bcStashAdv_cost port _
  have hZ := bcCtrlEnvOn_isPPT n bitsPort [true]
  have hcost := bcCtrlEnvOn_cost n bitsPort [true]
  exact ⟨hnot, fun h => hnot h.2,
    execCap_authGMWWordProtocolOfBC_of_cost n hcap hA hAcost C Z hcost,
    execCap_fAuthGMWWord_compSim_of_cost n cap (authGMWSimWordOfBC_isPPT n hcap) hA hAcost C Z
      hcost,
    isPPT_ideal_exec_authGMWWordOfBC_execCut n hcap hA hAcost C hZ hcost,
    isPPT_real_exec_authGMWWordOfBC_execCut n hcap hA hAcost C hZ hcost⟩

/-- Concrete non-steady adversary witness across `n = 1` (arbitrary `C : Finset (Fin 1)`) and
`n = 3` (arbitrary `C : Finset (Fin 3)`), at both `bcCap` and super-polynomial `cap κ = 2 ^ κ`:
`bcStashAdv` fails `SteadyAdversaryAdmissible` and `authGMWWordOfBCExecCutSource.Eligible`, yet
satisfies real/ideal `ExecCap` and both untruncated closed `IsPPT encBool` output laws. -/
example (C1 : Finset (Fin 1)) (C3 : Finset (Fin 3)) :
    let port1 := authGMWBCRealNetPort 1
    let slot1₁ : Fin (pairCount 1 + 2) := (0 : Fin (pairCount 1 + 1)).succ
    let A1 := bcStashAdv (n := 1) port1 (.inr (.sub slot1₁ (.inl (0, .queryCommit 0 0))))
    let Z1 := bcCtrlEnvOn 1 (R := List Bool) [true]
    let port3 := authGMWBCRealNetPort 3
    let slot1₃ : Fin (pairCount 3 + 2) := (0 : Fin (pairCount 3 + 1)).succ
    let A3 := bcStashAdv (n := 3) port3 (.inr (.sub slot1₃ (.inl (0, .queryCommit 0 0))))
    let Z3 := bcCtrlEnvOn 3 (R := List Bool) [true]
    ¬ SteadyAdversaryAdmissible port1 bitsPort A1 ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord 1 bcCap).toProtocol
        (compSim (authGMWSimWordOfBC 1 bcCap) A1) C1 Z1 κ z) ∧
      IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfBC 1 bcCap) A1 C1 Z1 κ z) ∧
      ¬ SteadyAdversaryAdmissible port3 bitsPort A3 ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord 3 fun k => 2 ^ k).toProtocol
        (compSim (authGMWSimWordOfBC 3 fun k => 2 ^ k) A3) C3 Z3 κ z) ∧
      IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfBC 3 fun k => 2 ^ k) A3 C3 Z3 κ z) :=
  let h1 := stashAdv_witness 1 C1 bcCap_polyTime
  let h3 := stashAdv_witness 3 C3 ComputableInPolyTime.binary_two_pow
  ⟨h1.1, h1.2.2.2.2.1, h1.2.2.2.2.2, h3.1, h3.2.2.2.2.1, h3.2.2.2.2.2⟩

/-! ### Echo-doubling separation from uncapped `authGMWWordTarget` -/

/-- Stateless adversary that ignores the network and doubles every control word `w ↦ w ++ w`. -/
private def bcDoublingAdv (n : ℕ) {NQ NR : Type} (_net : WordPort NQ NR) :
    Adversary n (List Bool) (List Bool) NQ NR := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

private theorem bcDoublingAdv_isPPT (n : ℕ) {NQ NR : Type} (net : WordPort NQ NR) :
    (bcDoublingAdv n net).IsPPT net bitsPort := by
  let EArg := encHandlerCall (encPPTParam n) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam n × (Unit × List Bool) × List Bool => x.2.1.2) EArg encBits := by
    unfold EArg encHandlerCall
    fun_prop
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (((hreq.bitsAppend hreq).prod
      (ComputableInPolyTime.const ([] : List Bool))).isOraclePPTOn).congr
        fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private theorem bcDoublingAdv_steady (n : ℕ) {NQ NR : Type} (net : WordPort NQ NR) :
    SteadyAdversaryAdmissible net bitsPort (bcDoublingAdv n net) where
  steady := by
    obtain ⟨a⟩ := bcDoublingAdv_isPPT n net
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Environment feeding each control reply back as the next control request for `κ + 1` rounds. -/
private def bcFeedbackEnv (n : ℕ) :
    Environment n (AuthGMWInput n) AuthGMWOutput (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query
      (spec := execSpec n (AuthGMWInput n) AuthGMWOutput (List Bool) (List Bool)) (.inr w)) [true]
  pure true

private theorem bcFeedbackEnv_isPPT (n : ℕ) [NeZero n] :
    (bcFeedbackEnv n).IsPPT (authGMWPartyPort n) bitsPort := by
  let iE := WordInterface.exec (authGMWPartyPort n) bitsPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool =>
      List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1) (by fun_prop) (ComputableInPolyTime.const [true])
    hstep (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun _ _ _ hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [bcFeedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun _ => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem two_pow_mul_le_of_bcRepliesFitOn {n : ℕ} [NeZero n] {ιI : Type} {I : ιI → Type}
    {iI : WordInterface I}
    {M : Machine I (execSpec n (AuthGMWInput n) AuthGMWOutput (List Bool) (List Bool))}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool →
      ProbOracleComp (execSpec n (AuthGMWInput n) AuthGMWOutput (List Bool) (List Bool)) Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec (authGMWPartyPort n) bitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec n (AuthGMWInput n) AuthGMWOutput (List Bool) (List Bool)) (.inr u)) w >>=
        cont) s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query
      (spec := execSpec n (AuthGMWInput n) AuthGMWOutput (List Bool) (List Bool)) (.inr w) >>= _) =
      prog at hfit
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

private theorem not_adversaryCap_bcFeedbackEnv (n : ℕ) [NeZero n] {NQ NR : Type}
    {net : WordPort NQ NR} {S : Adversary n (List Bool) (List Bool) NQ NR} (C : Finset (Fin n))
    (hS : ∀ κ w s, ∃ s', ((S κ C).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap (authGMWPartyPort n) net bitsPort S C (bcFeedbackEnv n) := by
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
  have h := two_pow_mul_le_of_bcRepliesFitOn (n := n) (M := liftAdversary (S κ C)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

private theorem doubling_separation (n : ℕ) [NeZero n] (C : Finset (Fin n)) :
    let port := authGMWBCRealNetPort n
    let A := bcDoublingAdv n port
    let S := compSim (authGMWSimWordOfBC n bcCap) A
    let fb := bcFeedbackEnv n
    (authGMWWordOfBCExecCutSource n bitsPort).Eligible bitsPort A ∧
    (authGMWOfBCSource n bitsPort).Tests (authGMWPartyPort n) bitsPort A C fb ∧
    Computational.Witness (authGMWPartyPort n) bitsPort (authGMWOfBCSource n bitsPort)
      (authGMWWordTarget n (List Bool) (List Bool)) (authGMWWordProtocolOfBC n bcCap)
      (fAuthGMWWord n bcCap).toProtocol A S ∧
    (authGMWWordTarget n (List Bool) (List Bool)).Tests (authGMWPartyPort n) bitsPort S C fb ∧
    ¬ Computational.AdversaryCap (authGMWPartyPort n) port bitsPort A C fb ∧
    ¬ Computational.AdversaryCap (authGMWPartyPort n) (authGMWIdealNetPort n) bitsPort S C fb ∧
    ¬ Computational.ExecCap (authGMWPartyPort n) (authGMWBackPort n) bitsPort
      (fAuthGMWWord n bcCap).toProtocol S C fb ∧
    ¬ (authGMWExecCutTarget n bcCap bitsPort).Tests (authGMWPartyPort n) bitsPort S C fb ∧
    ¬ (authGMWWordOfBCExecCutSource n bitsPort).Tests (authGMWPartyPort n) bitsPort A C fb ∧
    ¬ Nonempty (Computational.Witness (authGMWPartyPort n) bitsPort (authGMWOfBCSource n bitsPort)
      (authGMWExecCutTarget n bcCap bitsPort) (authGMWWordProtocolOfBC n bcCap)
      (fAuthGMWWord n bcCap).toProtocol A S) := by
  intro port A S fb
  have hA : (authGMWWordOfBCExecCutSource n bitsPort).Eligible bitsPort A :=
    ⟨bcDoublingAdv_isPPT n port, bcDoublingAdv_steady n port⟩
  have hNoRealCap : ¬ Computational.AdversaryCap (authGMWPartyPort n) port
      bitsPort A C fb := not_adversaryCap_bcFeedbackEnv n C fun _ _ s => ⟨s, rfl⟩
  have hNoIdealCap : ¬ Computational.AdversaryCap (authGMWPartyPort n) (authGMWIdealNetPort n)
      bitsPort S C fb :=
    not_adversaryCap_bcFeedbackEnv n C fun _ _ s => ⟨s, by
      simp only [S, compSim, Machine.comp, A, bcDoublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩
  have hNoTarget : ¬ (authGMWExecCutTarget n bcCap bitsPort).Tests (authGMWPartyPort n) bitsPort
      S C fb := fun h => hNoIdealCap ((tests_authGMWExecCutTarget_iff n bcCap bitsPort S C fb).mp
        h).2
  exact ⟨hA, ⟨bcFeedbackEnv_isPPT n, trivial⟩,
    authGMWWordOfBCWitness_of_syncBarrier n bcCap_polyTime bcCap_polynomiallyBounded bitsPort hA,
    ⟨bcFeedbackEnv_isPPT n, trivial⟩, hNoRealCap, hNoIdealCap, fun h => hNoIdealCap h.1, hNoTarget,
    fun h => hNoTarget ((authGMWWordOfBC_execCut_admissible_witness_of_syncBarrier n bcCap_polyTime
      bcCap_polynomiallyBounded bitsPort hA).carry C fb h),
    fun ⟨w⟩ => hNoTarget (w.carry C fb ⟨bcFeedbackEnv_isPPT n, trivial⟩)⟩

/-- Echo-doubling separation at `n = 1` and arbitrary `C`: uncapped `authGMWOfBCSource` and
`authGMWWordTarget` admit `bcFeedbackEnv 1` with `bcDoublingAdv 1 (authGMWBCRealNetPort 1)` and
`compSim (authGMWSimWordOfBC 1 bcCap) (bcDoublingAdv 1 (authGMWBCRealNetPort 1))`, whereas
`authGMWExecCutTarget` rejects the doubling simulator (`¬ AdversaryCap`, `¬ ExecCap`, no `Witness`
from uncapped source to `authGMWExecCutTarget`). -/
example (C1 : Finset (Fin 1)) :
    let A1 := bcDoublingAdv 1 (authGMWBCRealNetPort 1)
    let S1 := compSim (authGMWSimWordOfBC 1 bcCap) A1
    ¬ (authGMWExecCutTarget 1 bcCap bitsPort).Tests (authGMWPartyPort 1) bitsPort S1 C1
        (bcFeedbackEnv 1) ∧
      ¬ (authGMWWordOfBCExecCutSource 1 bitsPort).Tests (authGMWPartyPort 1) bitsPort
        A1 C1 (bcFeedbackEnv 1) ∧
      ¬ Nonempty (Computational.Witness (authGMWPartyPort 1) bitsPort (authGMWOfBCSource 1 bitsPort)
        (authGMWExecCutTarget 1 bcCap bitsPort) (authGMWWordProtocolOfBC 1 bcCap)
        (fAuthGMWWord 1 bcCap).toProtocol A1 S1) :=
  let h1 := doubling_separation 1 C1
  ⟨h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2⟩

/-- Echo-doubling separation at `n = 3` and arbitrary `C`, plus positive closed `IsPPT` execution
of `bcDoublingAdv 3 (authGMWBCRealNetPort 3)` against the poly-cost environment
`bcCtrlEnvOn 3 [true]`. -/
example (C3 : Finset (Fin 3)) :
    let port3 := authGMWBCRealNetPort 3
    let A3 := bcDoublingAdv 3 port3
    let S3 := compSim (authGMWSimWordOfBC 3 bcCap) A3
    ¬ (authGMWExecCutTarget 3 bcCap bitsPort).Tests (authGMWPartyPort 3) bitsPort S3 C3
        (bcFeedbackEnv 3) ∧
      ¬ (authGMWWordOfBCExecCutSource 3 bitsPort).Tests (authGMWPartyPort 3) bitsPort
        A3 C3 (bcFeedbackEnv 3) ∧
      ¬ Nonempty (Computational.Witness (authGMWPartyPort 3) bitsPort (authGMWOfBCSource 3 bitsPort)
        (authGMWExecCutTarget 3 bcCap bitsPort) (authGMWWordProtocolOfBC 3 bcCap)
        (fAuthGMWWord 3 bcCap).toProtocol A3 S3) ∧
      IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfBC 3 bcCap) A3 C3
        (bcCtrlEnvOn 3 [true]) κ z) :=
  let h3 := doubling_separation 3 C3
  ⟨h3.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.2,
    isPPT_real_exec_authGMWWordOfBC_execCut 3 bcCap_polyTime
      (bcDoublingAdv_isPPT 3 (authGMWBCRealNetPort 3))
      (bcDoublingAdv_steady 3 (authGMWBCRealNetPort 3)).requestCostBounded C3
      (bcCtrlEnvOn_isPPT 3 bitsPort [true]) (bcCtrlEnvOn_cost 3 bitsPort [true])⟩

end CslibFrontierTests.Crypto.UCAuthGMWWordOfBCExecCut

namespace CslibFrontierTests.Crypto.UCAuthGMWWordOfHCom2ExecCut

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped NNReal
open UCAuthGMWWordOfBC (bcCap bcCap_polyTime bcCap_polynomiallyBounded)
open UCAuthGMWWordOfBCExecCut (bcCtrlEnvOn bcCtrlEnvOn_isPPT bcCtrlEnvOn_cost bcStashAdv
  bcStashAdv_isPPT bcStashAdv_cost not_steady_bcStashAdv bcDoublingAdv bcDoublingAdv_isPPT
  bcDoublingAdv_steady bcFeedbackEnv bcFeedbackEnv_isPPT not_adversaryCap_bcFeedbackEnv)
open UCMultiHComExecCut (bitsPort)

/-! ### Interactive `(κ, z)`-scaling environment (unbounded in each argument) -/

/-- Interactive environment over `authGMWOfHCom2RealNetPort n` whose wire index `κ + z.length`
scales with both `κ` and `z.length`, sending party `.openTo`, network `.startOpen`, and party
`.queryOpen`, and xoring the reply presence with `z.headD false`. -/
private def hcom2ScaleEnv (n : ℕ) [NeZero n] :
    Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2RealQ n) (AuthGMWOfHCom2RealR n) := fun κ z => do
  let w := κ + z.length
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ _ _) (.inl (0, .openTo w 0))
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ _ _)
    (.inr (.inr (.outer (.startOpen 0 w 0))))
  let o ← ProbOracleComp.query (spec := execSpec n _ _ _ _) (.inl (0, .queryOpen w))
  pure (o.isSome ^^ z.headD false)

private theorem hcom2ScaleEnv_isPPT (n : ℕ) [NeZero n] :
    (hcom2ScaleEnv n).IsPPT (authGMWPartyPort n) (authGMWOfHCom2RealNetPort n) := by
  let iE := WordInterface.exec (authGMWPartyPort n) (authGMWOfHCom2RealNetPort n)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hw : ComputableInPolyTime (fun e : EnvParam => e.secParam + e.aux.length) encEnvParam
      encNat := by
    have hu : ComputableInPolyTime (fun e : EnvParam => e.secParam + e.aux.length) encEnvParam
        encUnary := by realize_ppt
    exact ComputableInPolyTime.unary_to_binary.comp hu
  have h0 : ComputableInPolyTime (fun _ : EnvParam => (0 : Fin n)) encEnvParam
      (encFinEnum (Fin n)) := .const 0
  have hp1 : ComputableInPolyTime (fun e : EnvParam =>
      (authGMWPartyPort n).query (0, .openTo (e.secParam + e.aux.length) 0)) encEnvParam encBits :=
    (h0.prod (computable_authGMWInput_openTo hw h0)).encoding_comp
  have hn : ComputableInPolyTime (fun e : EnvParam =>
      (authGMWOfHCom2RealNetPort n).query (.inr (.outer (.startOpen 0
        (e.secParam + e.aux.length) 0)))) encEnvParam encBits :=
    (ComputableInPolyTime.bitsAppend (.const [true, false])
      (computable_authGMWNetQ_startOpen h0 hw h0).encoding_comp).of_enc_eq fun _ => rfl
  have hp2 : ComputableInPolyTime (fun e : EnvParam =>
      (authGMWPartyPort n).query (0, .queryOpen (e.secParam + e.aux.length)))
      encEnvParam encBits :=
    (h0.prod (computable_authGMWInput_queryOpen hw)).encoding_comp
  have hq1 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ()) hp1 hlim
  have hq2 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ()) hn hlim
  have hq3 := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ()) hp2 hlim
  have _ := (authGMWPartyPort n).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((authGMWPartyPort n).replyDecoder.decode p.2).isSome ^^ p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (hq1.seq (hq2.seq (hq3.bind_with
    (second := fun e u => pure (((authGMWPartyPort n).replyDecoder.decode u).isSome ^^
      e.aux.headD false)) hfin.isOraclePPTOn))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [hcom2ScaleEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem hcom2ScaleEnv_cost (n : ℕ) [NeZero n] :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) (authGMWOfHCom2RealNetPort n)).requestCost
        (hcom2ScaleEnv n κ z) (B (κ, z)) := by
  have hw : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + p.2.length)
      (encProd encUnary encBits) encNat := by
    have hu : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + p.2.length)
        (encProd encUnary encBits) encUnary := by realize_ppt
    exact ComputableInPolyTime.unary_to_binary.comp hu
  have h0 : ComputableInPolyTime (fun _ : ℕ × List Bool => (0 : Fin n))
      (encProd encUnary encBits) (encFinEnum (Fin n)) := .const 0
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool =>
      (authGMWPartyPort n).query (0, .openTo (p.1 + p.2.length) 0))
      (encProd encUnary encBits) encBits :=
    (h0.prod (computable_authGMWInput_openTo hw h0)).encoding_comp
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool =>
      (authGMWOfHCom2RealNetPort n).query (.inr (.outer (.startOpen 0 (p.1 + p.2.length) 0))))
      (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.bitsAppend (.const [true, false])
      (computable_authGMWNetQ_startOpen h0 hw h0).encoding_comp).of_enc_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool =>
      (authGMWPartyPort n).query (0, .queryOpen (p.1 + p.2.length)))
      (encProd encUnary encBits) encBits :=
    (h0.prod (computable_authGMWInput_queryOpen hw)).encoding_comp
  exact ⟨fun p =>
      ((authGMWPartyPort n).query (0, .openTo (p.1 + p.2.length) 0)).length + 1 +
      (((authGMWOfHCom2RealNetPort n).query
          (.inr (.outer (.startOpen 0 (p.1 + p.2.length) 0)))).length + 1 +
      (((authGMWPartyPort n).query (0, .queryOpen (p.1 + p.2.length))).length + 1 + 0)),
    by realize_ppt, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- `hcom2ScaleEnv n` has genuinely unbounded request cost in each argument separately: both in `κ`
at fixed `z = []` (at `κ = 2 ^ B`) and in `z` at fixed `κ = 0` (at `z = List.replicate (2 ^ B)
false`). -/
private example (n : ℕ) [NeZero n] :
    (¬ ∃ B : ℕ, ∀ κ, OracleComp.IsCostBounded
      (WordInterface.exec (authGMWPartyPort n) (authGMWOfHCom2RealNetPort n)).requestCost
      (hcom2ScaleEnv n κ []) B) ∧
    (¬ ∃ B : ℕ, ∀ z, OracleComp.IsCostBounded
      (WordInterface.exec (authGMWPartyPort n) (authGMWOfHCom2RealNetPort n)).requestCost
      (hcom2ScaleEnv n 0 z) B) := by
  have hpow (B : ℕ) : (encNat (2 ^ B)).length = B + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_pow]
  refine ⟨fun ⟨B, hB⟩ => ?_, fun ⟨B, hB⟩ => ?_⟩
  · have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp (hB (2 ^ B))).1
    have hlen := length_authGMWPartyPort_query_openTo_le n 0 (2 ^ B) 0
    have hp := hpow B
    change ((authGMWPartyPort n).query (0, .openTo (2 ^ B) 0)).length + 1 ≤ B at h1
    omega
  · have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp (hB (List.replicate (2 ^ B) false))).1
    have hlen := length_authGMWPartyPort_query_openTo_le n 0 (2 ^ B) 0
    have hp := hpow B
    change ((authGMWPartyPort n).query
      (0, .openTo (0 + (List.replicate (2 ^ B) false).length) 0)).length + 1 ≤ B at h1
    rw [List.length_replicate, Nat.zero_add] at h1
    omega

/-! ### Positive non-vacuity (`n = 1, 2, 3`, arbitrary `C`) and pointwise bounds -/

private theorem hcom2ExecCut_positive_all (n : ℕ) [NeZero n] (C : Finset (Fin n)) :
    let port := authGMWOfHCom2RealNetPort n
    let D := dummyAdversary n (AuthGMWOfHCom2RealQ n) (AuthGMWOfHCom2RealR n)
    let SD := authGMWSimWordOfHCom2 n bcCap
    let Z := hcom2ScaleEnv n
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (authGMWWordOfHCom2ExecCutSource n port).Eligible port D ∧
    (authGMWWordOfHCom2ExecCutSource n port).Tests (authGMWPartyPort n) port D C Z ∧
    SteadyAdversaryAdmissible (authGMWIdealNetPort n) port SD ∧
    SD.IsPPT (authGMWIdealNetPort n) port ∧
    (authGMWExecCutTarget n bcCap port).Tests (authGMWPartyPort n) port SD C Z ∧
    (authGMWExecCutTarget n bcCap port).Tests (authGMWPartyPort n) port (compSim SD D) C Z ∧
    Computational.ExecCap (authGMWPartyPort n) (authGMWOfHCom2CompNetPort n) port
      (authGMWWordProtocolOfHCom2 n bcCap) D C Z ∧
    IsPPT encBool (fun κ z => exec (fAuthGMWWord n bcCap).toProtocol SD C Z κ z) ∧
    IsPPT encBool (fun κ z => exec (fAuthGMWWord n bcCap).toProtocol (compSim SD D) C Z κ z) ∧
    IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfHCom2 n bcCap) D C Z κ z) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (authGMWWordProtocolOfHCom2 n bcCap) D C Z) draw κ)
      (Computational.sampled (exec (fAuthGMWWord n bcCap).toProtocol SD C Z) draw κ)) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (authGMWWordProtocolOfHCom2 n bcCap) D C Z) draw κ)
      (Computational.sampled (exec (fAuthGMWWord n bcCap).toProtocol (compSim SD D) C Z)
        draw κ)) := by
  intro port D SD Z draw
  have hD : (authGMWWordOfHCom2ExecCutSource n port).Eligible port D :=
    authGMWOfHCom2Source_eligible_dummy n
  have hZ : (authGMWWordOfHCom2ExecCutSource n port).Tests (authGMWPartyPort n) port D C Z :=
    ⟨hcom2ScaleEnv_isPPT n, hcom2ScaleEnv_cost n⟩
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  have hdw := authGMWWordOfHCom2_execCut_dummy_witness_of_syncBarrier n bcCap_polyTime
    bcCap_polynomiallyBounded
  have haw := authGMWWordOfHCom2_execCut_admissible_witness_of_syncBarrier n bcCap_polyTime
    bcCap_polynomiallyBounded port hD
  exact ⟨hD, hZ, steadyAdversaryAdmissible_authGMWSimWordOfHCom2 n bcCap_polyTime,
    authGMWSimWordOfHCom2_isPPT n bcCap_polyTime, hdw.carry C Z hZ, haw.carry C Z hZ,
    execCap_authGMWWordProtocolOfHCom2_of_cost n bcCap_polyTime hD.1 hD.2.requestCostBounded
      C Z hZ.2,
    hdw.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex (authGMWInputPort n))
      (fAuthGMWWord_isPPT n bcCap_polyTime).toProtocol hZ,
    isPPT_ideal_exec_authGMWWordOfHCom2_execCut n bcCap_polyTime hD.1 hD.2.requestCostBounded
      C hZ.1 hZ.2,
    isPPT_real_exec_authGMWWordOfHCom2_execCut n bcCap_polyTime hD.1 hD.2.requestCostBounded
      C hZ.1 hZ.2,
    hdw.close C Z hZ draw hdraw, haw.close C Z hZ draw hdraw⟩

/-- Positive non-vacuity across `n = 1, 2, 3` and every static corruption set `C`, plus polymorphic
`EmulatesOn` at both `bcCap` and boundary `cap = fun _ => 0`. -/
private example (C1 : Finset (Fin 1)) (C2 : Finset (Fin 2)) (C3 : Finset (Fin 3)) {Q R : Type}
    (control : WordPort Q R) :
    (authGMWExecCutTarget 1 bcCap (authGMWOfHCom2RealNetPort 1)).Tests (authGMWPartyPort 1)
        (authGMWOfHCom2RealNetPort 1) (authGMWSimWordOfHCom2 1 bcCap) C1 (hcom2ScaleEnv 1) ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord 1 bcCap).toProtocol
        (compSim (authGMWSimWordOfHCom2 1 bcCap) (dummyAdversary 1 _ _)) C1
        (hcom2ScaleEnv 1) κ z) ∧
      IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfHCom2 2 bcCap)
        (dummyAdversary 2 _ _) C2 (hcom2ScaleEnv 2) κ z) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec (authGMWWordProtocolOfHCom2 3 bcCap)
          (dummyAdversary 3 _ _) C3 (hcom2ScaleEnv 3)) (fun k => pure (encUnary k)) κ)
        (Computational.sampled (exec (fAuthGMWWord 3 bcCap).toProtocol
          (compSim (authGMWSimWordOfHCom2 3 bcCap) (dummyAdversary 3 _ _)) C3
          (hcom2ScaleEnv 3)) (fun k => pure (encUnary k)) κ)) ∧
      Computational.EmulatesOn (authGMWPartyPort 1) control
        (authGMWWordOfHCom2ExecCutSource 1 control) (authGMWExecCutTarget 1 bcCap control)
        (authGMWWordProtocolOfHCom2 1 bcCap) (fAuthGMWWord 1 bcCap).toProtocol ∧
      Computational.EmulatesOn (authGMWPartyPort 1) control
        (authGMWWordOfHCom2ExecCutSource 1 control) (authGMWExecCutTarget 1 (fun _ => 0) control)
        (authGMWWordProtocolOfHCom2 1 fun _ => 0) (fAuthGMWWord 1 fun _ => 0).toProtocol ∧
      Computational.EmulatesOn (authGMWPartyPort 3) control
        (authGMWWordOfHCom2ExecCutSource 3 control) (authGMWExecCutTarget 3 bcCap control)
        (authGMWWordProtocolOfHCom2 3 bcCap) (fAuthGMWWord 3 bcCap).toProtocol ∧
      Computational.EmulatesOn (authGMWPartyPort 3) control
        (authGMWWordOfHCom2ExecCutSource 3 control) (authGMWExecCutTarget 3 (fun _ => 0) control)
        (authGMWWordProtocolOfHCom2 3 fun _ => 0) (fAuthGMWWord 3 fun _ => 0).toProtocol := by
  have h1 := hcom2ExecCut_positive_all 1 C1
  have h2 := hcom2ExecCut_positive_all 2 C2
  have h3 := hcom2ExecCut_positive_all 3 C3
  have hzero : ComputableInPolyTime (fun _ : ℕ => 0) encUnary encNat := .const 0
  have hzeroP : PolynomiallyBounded (fun _ : ℕ => 0) := by fun_prop
  exact ⟨h1.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.1,
    h3.2.2.2.2.2.2.2.2.2.2.2,
    authGMWWordOfHCom2_emulatesOn_execCut_admissible_of_syncBarrier 1 bcCap_polyTime
      bcCap_polynomiallyBounded control,
    authGMWWordOfHCom2_emulatesOn_execCut_admissible_of_syncBarrier 1 hzero hzeroP control,
    authGMWWordOfHCom2_emulatesOn_execCut_admissible_of_syncBarrier 3 bcCap_polyTime
      bcCap_polynomiallyBounded control,
    authGMWWordOfHCom2_emulatesOn_execCut_admissible_of_syncBarrier 3 hzero hzeroP control⟩

/-- Pointwise `advantage_authGMWWordProtocolOfHCom2_fAuthGMWWord_compSim_le` across `n = 0`
(zero error), `cap = 0` (zero error for arbitrary `n`), and `n = 3` (arbitrary unbounded `A`, `Z`,
`C`, and `< 1` combined bound at `κ = 20`). -/
private example {Q R : Type}
    (A0 : ExecAdversary 0 (AuthGMWInput 0) AuthGMWOutput
      (AuthGMWOfHCom2CompNetQ 0) (AuthGMWOfHCom2CompNetR 0) Q R)
    (Z0 : Environment 0 (AuthGMWInput 0) AuthGMWOutput Q R)
    (n : ℕ) (An : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2CompNetQ n) (AuthGMWOfHCom2CompNetR n) Q R)
    (Cn : Finset (Fin n)) (Zn : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (A3 : ExecAdversary 3 (AuthGMWInput 3) AuthGMWOutput
      (AuthGMWOfHCom2CompNetQ 3) (AuthGMWOfHCom2CompNetR 3) Q R)
    (C3 : Finset (Fin 3)) (Z3 : Environment 3 (AuthGMWInput 3) AuthGMWOutput Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (authGMWWordProtocolOfHCom2 0 bcCap) (fAuthGMWWord 0 bcCap).toProtocol A0
        (compSim (authGMWSimWordOfHCom2 0 bcCap) A0) ∅ Z0 κ z = 0 ∧
      advantage (authGMWWordProtocolOfHCom2 n fun _ => 0)
        (fAuthGMWWord n fun _ => 0).toProtocol An
        (compSim (authGMWSimWordOfHCom2 n fun _ => 0) An) Cn Zn κ z = 0 ∧
      advantage (authGMWWordProtocolOfHCom2 3 bcCap) (fAuthGMWWord 3 bcCap).toProtocol A3
        (compSim (authGMWSimWordOfHCom2 3 bcCap) A3) C3 Z3 20 z < 1 := by
  have h0 := advantage_authGMWWordProtocolOfHCom2_fAuthGMWWord_compSim_le 0 bcCap A0 ∅ Z0 κ z
  have hz := advantage_authGMWWordProtocolOfHCom2_fAuthGMWWord_compSim_le n (fun _ => 0) An Cn Zn
    κ z
  have h3 := (advantage_authGMWWordProtocolOfHCom2_fAuthGMWWord_compSim_le 3 bcCap A3 C3 Z3 20
    z).trans (add_le_add le_rfl (corruptErr_le_authGMWWordErr bcCap C3 20))
  have hlt : ((3 * authGMWMultiCap 3 bcCap 20 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (20 + 1) +
      authGMWWordErr 3 bcCap 20 < 1 := by
    norm_num [authGMWMultiCap, mpGMWMultiStride, authGMWWordErr, bcCap]
  refine ⟨nonpos_iff_eq_zero.mp (by simpa using h0),
    nonpos_iff_eq_zero.mp (by simpa [authGMWMultiCap] using hz), h3.trans_lt hlt⟩

/-- Scaling schedules: re-exported ideal caps hold at doubly exponential `2 ^ (2 ^ κ)` with no
computability or growth premise, while simulator certificates, real-side `ExecCap`, and both closed
`IsPPT` output laws hold at super-polynomial `cap κ = 2 ^ κ` without `PolynomiallyBounded cap`,
where the statistical error bound is not negligible. -/
private example (n : ℕ) [NeZero n] (C : Finset (Fin n)) :
    let towerCap : ℕ → ℕ := fun κ => 2 ^ (2 ^ κ)
    let expCap : ℕ → ℕ := fun κ => 2 ^ κ
    let port := authGMWOfHCom2RealNetPort n
    let D := dummyAdversary n (AuthGMWOfHCom2RealQ n) (AuthGMWOfHCom2RealR n)
    let Z := hcom2ScaleEnv n
    Computational.ProtocolCap (authGMWPartyPort n) (authGMWBackPort n)
        (fAuthGMWWord n towerCap).toProtocol (authGMWSimWordOfHCom2 n expCap) C Z ∧
      Computational.ExecCap (authGMWPartyPort n) (authGMWBackPort n) port
        (fAuthGMWWord n towerCap).toProtocol (authGMWSimWordOfHCom2 n expCap) C Z ∧
      ((authGMWExecCutTarget n towerCap port).Tests (authGMWPartyPort n) port
          (authGMWSimWordOfHCom2 n expCap) C Z ↔
        Z.IsPPT (authGMWPartyPort n) port ∧
          Computational.AdversaryCap (authGMWPartyPort n) (authGMWIdealNetPort n) port
            (authGMWSimWordOfHCom2 n expCap) C Z) ∧
      SteadyAdversaryAdmissible (authGMWIdealNetPort n) port (authGMWSimWordOfHCom2 n expCap) ∧
      Computational.ExecCap (authGMWPartyPort n) (authGMWOfHCom2CompNetPort n) port
        (authGMWWordProtocolOfHCom2 n expCap) D C Z ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord n expCap).toProtocol
        (compSim (authGMWSimWordOfHCom2 n expCap) D) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfHCom2 n expCap) D C Z κ z) ∧
      ¬ Negligible (fun κ => ((n * authGMWMultiCap n expCap κ : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (κ + 1) + authGMWWordErr n expCap κ) := by
  intro towerCap expCap port D Z
  have hexp : ComputableInPolyTime expCap encUnary encNat := ComputableInPolyTime.binary_two_pow
  have hD := authGMWOfHCom2Source_eligible_dummy n
  refine ⟨protocolCap_fAuthGMWWord n towerCap _ C Z,
    execCap_fAuthGMWWord_of_cost n towerCap (authGMWSimWordOfHCom2_isPPT n hexp) C Z
      (hcom2ScaleEnv_cost n),
    tests_authGMWExecCutTarget_iff n towerCap port _ C Z,
    steadyAdversaryAdmissible_authGMWSimWordOfHCom2 n hexp,
    execCap_authGMWWordProtocolOfHCom2_of_cost n hexp hD.1 hD.2.requestCostBounded C Z
      (hcom2ScaleEnv_cost n),
    isPPT_ideal_exec_authGMWWordOfHCom2_execCut n hexp hD.1 hD.2.requestCostBounded C
      (hcom2ScaleEnv_isPPT n) (hcom2ScaleEnv_cost n),
    isPPT_real_exec_authGMWWordOfHCom2_execCut n hexp hD.1 hD.2.requestCostBounded C
      (hcom2ScaleEnv_isPPT n) (hcom2ScaleEnv_cost n), fun hneg => ?_⟩
  refine Crypto.not_negligible_const (c := (2 : ℝ≥0)⁻¹) (by norm_num)
    (negligible_of_le hneg fun κ => ?_)
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hm : 1 ≤ n * mpGMWMultiStride n κ := by
    have : 1 ≤ mpGMWMultiStride n κ := by
      unfold mpGMWMultiStride
      omega
    exact Nat.mul_le_mul hn1 this
  have hpow : ((2 : ℝ≥0) ^ κ) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) = (2 : ℝ≥0)⁻¹ := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  have hle : (2 : ℝ≥0)⁻¹ ≤
      ((n * authGMWMultiCap n expCap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
    have hmR : (1 : ℝ≥0) ≤ ((n * mpGMWMultiStride n κ : ℕ) : ℝ≥0) := by exact_mod_cast hm
    calc (2 : ℝ≥0)⁻¹ = 1 * ((2 : ℝ≥0) ^ κ * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by rw [one_mul, hpow]
      _ ≤ ((n * mpGMWMultiStride n κ : ℕ) : ℝ≥0) *
          ((2 : ℝ≥0) ^ κ * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := mul_le_mul_of_nonneg_right hmR zero_le
      _ = ((n * authGMWMultiCap n expCap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
          dsimp only [authGMWMultiCap, expCap]
          rw [← Nat.mul_assoc]
          push_cast
          ring
  exact hle.trans (le_add_of_nonneg_right zero_le)

/-! ### Concrete non-steady adversary witness (`bcStashAdv`) -/

private theorem hcom2StashAdv_witness (n : ℕ) [NeZero n] (C : Finset (Fin n)) {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    let port := authGMWOfHCom2RealNetPort n
    let slot0 : Fin (pairCount n + 1) := 0
    let A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
        (AuthGMWOfHCom2CompNetQ n) (AuthGMWOfHCom2CompNetR n) (List Bool) (List Bool) :=
      bcStashAdv port (.inr (.sub slot0 (.inl (0, .queryCommit 0 0))))
    let Z : Environment n (AuthGMWInput n) AuthGMWOutput (List Bool) (List Bool) :=
      bcCtrlEnvOn n [true]
    ¬ SteadyAdversaryAdmissible port bitsPort A ∧
      ¬ (authGMWWordOfHCom2ExecCutSource n bitsPort).Eligible bitsPort A ∧
      Computational.ExecCap (authGMWPartyPort n) (authGMWOfHCom2CompNetPort n) bitsPort
        (authGMWWordProtocolOfHCom2 n cap) A C Z ∧
      Computational.ExecCap (authGMWPartyPort n) (authGMWBackPort n) bitsPort
        (fAuthGMWWord n cap).toProtocol (compSim (authGMWSimWordOfHCom2 n cap) A) C Z ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord n cap).toProtocol
        (compSim (authGMWSimWordOfHCom2 n cap) A) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfHCom2 n cap) A C Z κ z) := by
  intro port slot0 A Z
  have hnot : ¬ SteadyAdversaryAdmissible port bitsPort A :=
    not_steady_bcStashAdv port _
      (r := fun k => .inr (.inr ⟨slot0, .inl (some (.committed 0 k))⟩)) fun a b h => by
        have h1 := Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h))
        have h2 := eq_of_heq h1.2
        exact (MultiHComOutput.committed.inj (Option.some.inj (Sum.inl.inj h2))).2
  have hA : A.IsPPT port bitsPort := bcStashAdv_isPPT port _
  have hAcost : AdversaryRequestCostBounded port bitsPort A := bcStashAdv_cost port _
  have hZ := bcCtrlEnvOn_isPPT n bitsPort [true]
  have hcost := bcCtrlEnvOn_cost n bitsPort [true]
  exact ⟨hnot, fun h => hnot h.2,
    execCap_authGMWWordProtocolOfHCom2_of_cost n hcap hA hAcost C Z hcost,
    execCap_fAuthGMWWord_compSim_of_cost n cap (authGMWSimWordOfHCom2_isPPT n hcap) hA hAcost
      C Z hcost,
    isPPT_ideal_exec_authGMWWordOfHCom2_execCut n hcap hA hAcost C hZ hcost,
    isPPT_real_exec_authGMWWordOfHCom2_execCut n hcap hA hAcost C hZ hcost⟩

/-- Concrete non-steady adversary witness across `n = 1` (arbitrary `C1`) at `bcCap` and `n = 3`
(arbitrary `C3`) at super-polynomial `cap κ = 2 ^ κ`: `bcStashAdv` fails `SteadyAdversaryAdmissible`
and `authGMWWordOfHCom2ExecCutSource.Eligible`, yet satisfies real/ideal `ExecCap` and both
untruncated closed `IsPPT encBool` output laws. -/
private example (C1 : Finset (Fin 1)) (C3 : Finset (Fin 3)) :
    let port1 := authGMWOfHCom2RealNetPort 1
    let A1 := bcStashAdv (n := 1) port1 (.inr (.sub (0 : Fin (pairCount 1 + 1))
      (.inl (0, .queryCommit 0 0))))
    let Z1 := bcCtrlEnvOn 1 (R := List Bool) [true]
    let port3 := authGMWOfHCom2RealNetPort 3
    let A3 := bcStashAdv (n := 3) port3 (.inr (.sub (0 : Fin (pairCount 3 + 1))
      (.inl (0, .queryCommit 0 0))))
    let Z3 := bcCtrlEnvOn 3 (R := List Bool) [true]
    ¬ SteadyAdversaryAdmissible port1 bitsPort A1 ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord 1 bcCap).toProtocol
        (compSim (authGMWSimWordOfHCom2 1 bcCap) A1) C1 Z1 κ z) ∧
      IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfHCom2 1 bcCap) A1 C1 Z1 κ z) ∧
      ¬ SteadyAdversaryAdmissible port3 bitsPort A3 ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord 3 fun k => 2 ^ k).toProtocol
        (compSim (authGMWSimWordOfHCom2 3 fun k => 2 ^ k) A3) C3 Z3 κ z) ∧
      IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfHCom2 3 fun k => 2 ^ k) A3 C3 Z3
        κ z) :=
  let h1 := hcom2StashAdv_witness 1 C1 bcCap_polyTime
  let h3 := hcom2StashAdv_witness 3 C3 ComputableInPolyTime.binary_two_pow
  ⟨h1.1, h1.2.2.2.2.1, h1.2.2.2.2.2, h3.1, h3.2.2.2.2.1, h3.2.2.2.2.2⟩

/-! ### Echo-doubling separation (`#10521`) from uncapped `authGMWWordTarget` -/

private theorem hcom2Doubling_separation (n : ℕ) [NeZero n] (C : Finset (Fin n)) :
    let port := authGMWOfHCom2RealNetPort n
    let A := bcDoublingAdv n port
    let S := compSim (authGMWSimWordOfHCom2 n bcCap) A
    let fb := bcFeedbackEnv n
    (authGMWWordOfHCom2ExecCutSource n bitsPort).Eligible bitsPort A ∧
    (authGMWOfHCom2Source n bitsPort).Tests (authGMWPartyPort n) bitsPort A C fb ∧
    Computational.Witness (authGMWPartyPort n) bitsPort (authGMWOfHCom2Source n bitsPort)
      (authGMWWordTarget n (List Bool) (List Bool)) (authGMWWordProtocolOfHCom2 n bcCap)
      (fAuthGMWWord n bcCap).toProtocol A S ∧
    (authGMWWordTarget n (List Bool) (List Bool)).Tests (authGMWPartyPort n) bitsPort S C fb ∧
    ¬ Computational.AdversaryCap (authGMWPartyPort n) port bitsPort A C fb ∧
    ¬ Computational.AdversaryCap (authGMWPartyPort n) (authGMWIdealNetPort n) bitsPort S C fb ∧
    ¬ Computational.ExecCap (authGMWPartyPort n) (authGMWOfHCom2CompNetPort n) bitsPort
      (authGMWWordProtocolOfHCom2 n bcCap) A C fb ∧
    ¬ Computational.ExecCap (authGMWPartyPort n) (authGMWBackPort n) bitsPort
      (fAuthGMWWord n bcCap).toProtocol S C fb ∧
    ¬ (authGMWExecCutTarget n bcCap bitsPort).Tests (authGMWPartyPort n) bitsPort S C fb ∧
    ¬ (authGMWWordOfHCom2ExecCutSource n bitsPort).Tests (authGMWPartyPort n) bitsPort A C fb ∧
    ¬ Nonempty (Computational.Witness (authGMWPartyPort n) bitsPort
      (authGMWOfHCom2Source n bitsPort) (authGMWExecCutTarget n bcCap bitsPort)
      (authGMWWordProtocolOfHCom2 n bcCap) (fAuthGMWWord n bcCap).toProtocol A S) := by
  intro port A S fb
  have hA : (authGMWWordOfHCom2ExecCutSource n bitsPort).Eligible bitsPort A :=
    ⟨bcDoublingAdv_isPPT n port, bcDoublingAdv_steady n port⟩
  have hUncapped : Computational.Witness (authGMWPartyPort n) bitsPort
      (authGMWOfHCom2Source n bitsPort) (authGMWWordTarget n (List Bool) (List Bool))
      (authGMWWordProtocolOfHCom2 n bcCap) (fAuthGMWWord n bcCap).toProtocol A S :=
    { eligible := ⟨hA.2.isPPT_compSim (authGMWSimWordOfHCom2_isPPT n bcCap_polyTime), trivial⟩
      carry _ _ hZ := ⟨hZ.1, trivial⟩
      close C' Z' _ draw _ :=
        negligible_of_le ((negligible_authGMWOfHCom2_err n bcCap_polynomiallyBounded).add
          (negligible_authGMWWordErr n bcCap_polynomiallyBounded)) fun κ =>
          Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
            (advantage_authGMWWordProtocolOfHCom2_fAuthGMWWord_compSim_le n bcCap A C' Z' κ
              z).trans (add_le_add le_rfl (corruptErr_le_authGMWWordErr bcCap C' κ)) }
  have hNoRealCap : ¬ Computational.AdversaryCap (authGMWPartyPort n) port bitsPort A C fb :=
    not_adversaryCap_bcFeedbackEnv n C fun _ _ s => ⟨s, rfl⟩
  have hNoIdealCap : ¬ Computational.AdversaryCap (authGMWPartyPort n) (authGMWIdealNetPort n)
      bitsPort S C fb :=
    not_adversaryCap_bcFeedbackEnv n C fun _ _ s => ⟨s, by
      simp only [S, compSim, Machine.comp, A, bcDoublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩
  have hNoTarget : ¬ (authGMWExecCutTarget n bcCap bitsPort).Tests (authGMWPartyPort n) bitsPort
      S C fb :=
    fun h => hNoIdealCap ((tests_authGMWExecCutTarget_iff n bcCap bitsPort S C fb).mp h).2
  exact ⟨hA, ⟨bcFeedbackEnv_isPPT n, trivial⟩, hUncapped, ⟨bcFeedbackEnv_isPPT n, trivial⟩,
    hNoRealCap, hNoIdealCap, fun h => hNoRealCap h.1, fun h => hNoIdealCap h.1, hNoTarget,
    fun h => hNoTarget ((authGMWWordOfHCom2_execCut_admissible_witness_of_syncBarrier n
      bcCap_polyTime bcCap_polynomiallyBounded bitsPort hA).carry C fb h),
    fun ⟨w⟩ => hNoTarget (w.carry C fb ⟨bcFeedbackEnv_isPPT n, trivial⟩)⟩

/-- Echo-doubling separation at `n = 1` and `n = 3` (arbitrary `C`), plus positive closed ideal and
real `IsPPT` executions when pairing `bcDoublingAdv 3 (authGMWOfHCom2RealNetPort 3)` with poly-cost
`bcCtrlEnvOn 3 [true]`. -/
private example (C1 : Finset (Fin 1)) (C3 : Finset (Fin 3)) :
    let port1 := authGMWOfHCom2RealNetPort 1
    let A1 := bcDoublingAdv 1 port1
    let S1 := compSim (authGMWSimWordOfHCom2 1 bcCap) A1
    let port3 := authGMWOfHCom2RealNetPort 3
    let A3 := bcDoublingAdv 3 port3
    let S3 := compSim (authGMWSimWordOfHCom2 3 bcCap) A3
    ¬ (authGMWExecCutTarget 1 bcCap bitsPort).Tests (authGMWPartyPort 1) bitsPort S1 C1
        (bcFeedbackEnv 1) ∧
      ¬ (authGMWWordOfHCom2ExecCutSource 1 bitsPort).Tests (authGMWPartyPort 1) bitsPort
        A1 C1 (bcFeedbackEnv 1) ∧
      ¬ Nonempty (Computational.Witness (authGMWPartyPort 1) bitsPort
        (authGMWOfHCom2Source 1 bitsPort) (authGMWExecCutTarget 1 bcCap bitsPort)
        (authGMWWordProtocolOfHCom2 1 bcCap) (fAuthGMWWord 1 bcCap).toProtocol A1 S1) ∧
      ¬ (authGMWExecCutTarget 3 bcCap bitsPort).Tests (authGMWPartyPort 3) bitsPort S3 C3
        (bcFeedbackEnv 3) ∧
      ¬ (authGMWWordOfHCom2ExecCutSource 3 bitsPort).Tests (authGMWPartyPort 3) bitsPort
        A3 C3 (bcFeedbackEnv 3) ∧
      ¬ Nonempty (Computational.Witness (authGMWPartyPort 3) bitsPort
        (authGMWOfHCom2Source 3 bitsPort) (authGMWExecCutTarget 3 bcCap bitsPort)
        (authGMWWordProtocolOfHCom2 3 bcCap) (fAuthGMWWord 3 bcCap).toProtocol A3 S3) ∧
      IsPPT encBool (fun κ z => exec (fAuthGMWWord 3 bcCap).toProtocol S3 C3
        (bcCtrlEnvOn 3 [true]) κ z) ∧
      IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfHCom2 3 bcCap) A3 C3
        (bcCtrlEnvOn 3 [true]) κ z) :=
  let h1 := hcom2Doubling_separation 1 C1
  let h3 := hcom2Doubling_separation 3 C3
  ⟨h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2,
    h3.2.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.2.2,
    isPPT_ideal_exec_authGMWWordOfHCom2_execCut 3 bcCap_polyTime
      (bcDoublingAdv_isPPT 3 (authGMWOfHCom2RealNetPort 3))
      (bcDoublingAdv_steady 3 (authGMWOfHCom2RealNetPort 3)).requestCostBounded C3
      (bcCtrlEnvOn_isPPT 3 bitsPort [true]) (bcCtrlEnvOn_cost 3 bitsPort [true]),
    isPPT_real_exec_authGMWWordOfHCom2_execCut 3 bcCap_polyTime
      (bcDoublingAdv_isPPT 3 (authGMWOfHCom2RealNetPort 3))
      (bcDoublingAdv_steady 3 (authGMWOfHCom2RealNetPort 3)).requestCostBounded C3
      (bcCtrlEnvOn_isPPT 3 bitsPort [true]) (bcCtrlEnvOn_cost 3 bitsPort [true])⟩

end CslibFrontierTests.Crypto.UCAuthGMWWordOfHCom2ExecCut

namespace CslibFrontierTests.Crypto.UCMaliciousGMWWordOfDolevStrongBitOT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.DolevStrong Cslib.Probability Turing.MultiTapeTM
open scoped NNReal
open UCMultiHComExecCut (bitsPort)
open UCAuthGMWWordOfBCExecCut (bcDoublingAdv bcDoublingAdv_isPPT bcDoublingAdv_steady bcStashAdv
  bcStashAdv_cost bcStashAdv_isPPT not_steady_bcStashAdv)

private abbrev DSBORealQ (n wIn : ℕ) : Type :=
  RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n)

private abbrev DSBORealR (n wOut : ℕ) : Type :=
  RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)

/-- One-party, one-bit circuit computing `x₀ ∧ x₀`. -/
private def dsboIdAndCircuit₁ : Circuits.Circuit Circuits.Boolean.signature (1 * 1) (1 * 1) where
  size := 1
  program := .gate .empty ⟨.and, fun _ => .input 0⟩
  outputs _ := .gate 0

/-- Three-party, one-bit-per-party circuit with outputs `x₀ ∧ x₁`, `(x₀ ∧ x₁) ∨ x₂`, and `x₂`. -/
private def dsboAndOrCircuit₃ : Circuits.Circuit Circuits.Boolean.signature (3 * 1) (3 * 1) where
  size := 2
  program := .gate (.gate .empty ⟨.and, fun | 0 => .input 0 | 1 => .input 1⟩)
    ⟨.or, fun | 0 => .gate 0 | 1 => .input 2⟩
  outputs := fun | 0 => .gate 0 | 1 => .gate 1 | 2 => .input 2

/-- Zero-gate, zero-output circuit for `(n, wIn)` boundary checks. -/
private def dsboEmptyOutCircuit (n wIn : ℕ) :
    Circuits.Circuit Circuits.Boolean.signature (n * wIn) (n * 0) where
  size := 0
  program := .empty
  outputs i := Fin.elim0 (Nat.mul_zero n ▸ i)

-- Computable (non-`noncomputable`) bindings across the `module` boundary.
private def dsboProto₃ := maliciousGMWWordProtocolOfDolevStrongBitOT 3 1 1 1 dsboAndOrCircuit₃
private def dsboSim₃ := maliciousGMWWordSimOfDolevStrongBitOT 3 1 1 1 dsboAndOrCircuit₃
private def dsboCallSrc₃ :=
  maliciousGMWWordOfDolevStrongBitOTThresholdCallSource 3 1 1 1 bitsPort
private def dsboExecCallSrc₃ :=
  maliciousGMWWordOfDolevStrongBitOTExecCutThresholdCallSource 3 1 1 1 bitsPort
private def dsboExecCallTgt₃ :=
  maliciousGMWAuthExecCutCallTarget 3 1 1 dsboAndOrCircuit₃ bitsPort

/-- Scaling strict-PPT auxiliary-input sampler emitting `encUnary κ`. -/
private def dsboUnaryDraw : Computational.Sampler := fun κ => pure (encUnary κ)

private theorem dsboUnaryDraw_isPPTOn : IsPPTOn encUnary encBits dsboUnaryDraw :=
  (ComputableInPolyTime.of_eq fun _ => rfl :
    ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn

private theorem gmwCapVal_dsboAndOr₃ : gmwCapVal 3 1 1 dsboAndOrCircuit₃ = 17 := by
  rw [gmwCapVal_eq, gmwOutBase_eq]
  rfl

private theorem dsboErr_52_4_bounds :
    (0 : ℝ≥0) < (pairCount 3 : ℝ≥0) *
      ((mulExtCap (authGMWPairCap (gmwCap 3 1 1 dsboAndOrCircuit₃)) 52 : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ 52) ∧
    (pairCount 3 : ℝ≥0) *
      ((mulExtCap (authGMWPairCap (gmwCap 3 1 1 dsboAndOrCircuit₃)) 52 : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ 52) <
      authGMWOfBitOTBaseErr 3 (gmwCap 3 1 1 dsboAndOrCircuit₃) 52 ∧
    authGMWOfBitOTBaseErr 3 (gmwCap 3 1 1 dsboAndOrCircuit₃) 52 <
      maliciousGMWWordOfDolevStrongBitOTErr 3 1 1 dsboAndOrCircuit₃ 52 4 ∧
    maliciousGMWWordOfDolevStrongBitOTErr 3 1 1 dsboAndOrCircuit₃ 52 4 < 1 := by
  have hp3 : pairCount 3 = 3 := by decide
  have hbud : gmwHybridBudget 3 1 1 dsboAndOrCircuit₃ = 21 := by
    rw [gmwHybridBudget_eq]
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [authGMWPairCap, mpGMWPairStride, mulExtCap, mulSlotStride, gmwCap,
      gmwCapVal_dsboAndOr₃, hp3]
    norm_num
  · simp only [authGMWOfBitOTBaseErr, authGMWBitOTComErr, authGMWOfHCom2OTBaseErr,
      hComMulOfHCom2Err, authGMWWordErr, authGMWMultiCap, mpGMWMultiStride, authGMWPairCap,
      mpGMWPairStride, mulExtCap, mulSlotStride, mulOTLen, mulCheckReps, gmwCap,
      gmwCapVal_dsboAndOr₃, hp3]
    norm_num
  · rw [maliciousGMWWordOfDolevStrongBitOTErr, authGMWOfBCBitOTErr]
    refine lt_add_of_pos_right _ ?_
    rw [hp3, hbud, hComMulBitOTOTErr, hComMulOTErr, hComMulOTCalls, hComMulBitOTSlotSimBudget,
      ucAbsorbBound, authGMWBCHybridBudget, authGMWHybridBudget]
    norm_num
  · simp only [maliciousGMWWordOfDolevStrongBitOTErr, authGMWOfBCBitOTErr,
      authGMWOfBitOTBaseErr, authGMWBitOTComErr, authGMWOfHCom2OTBaseErr, hComMulOfHCom2Err,
      authGMWWordErr, hComMulBitOTOTErr, hComMulOTErr, hComMulOTCalls, hComMulBitOTSlotSimBudget,
      ucAbsorbBound, authGMWBCHybridBudget, authGMWHybridBudget, authGMWMultiCap, mpGMWMultiStride,
      authGMWPairCap, mpGMWPairStride, mulExtCap, mulSlotStride, mulOTLen, mulCheckReps, gmwCap,
      gmwCapVal_dsboAndOr₃, hbud, hp3]
    norm_num

private def dsboSlot0BroadcastQuery (n : ℕ) [NeZero n] : DSBORealQ n 1 :=
  .inr (.inr (.inr (.sub 0 (.inl ((0 : Fin n), (⟨0, 0⟩, .broadcast [true]))))))

private def dsboSlot0AdvanceQuery (n : ℕ) [NeZero n] : DSBORealQ n 1 :=
  .inr (.inr (.inr (.sub 0 (.inr (.inr (.inr (⟨0, 0⟩, .advanceRound)))))))

private def dsboRecvQuery (n : ℕ) [NeZero n] (i : Fin n) : DSBORealQ n 1 :=
  .inr (.inr (.inr (.outer (.recv i (.openReady 0 0 i)))))

private theorem computable_dsboInput_queryOn (n : ℕ) [NeZero n] {α : Type} {enc : α ↪ List Bool}
    {b : α → Bool} (hb : ComputableInPolyTime b enc encBool) (i : Fin n) :
    ComputableInPolyTime (fun a => (sfePartyPort n 1 1).query (i, .input fun _ => b a))
      enc encBits := by
  convert ComputableInPolyTime.ite hb
    (.const ((sfePartyPort n 1 1).query (i, .input fun _ => true)))
    (.const ((sfePartyPort n 1 1).query (i, .input fun _ => false))) using 2 with a
  cases b a <;> rfl

/-- Interactive environment submitting `z.headD false`, triggering slot-`0` Dolev–Strong
`.broadcast`/`.advanceRound` plus outer `.recv`, and polling party `2`. -/
private def dsboNetPollEnv₃ :
    Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (DSBORealQ 3 1) (DSBORealR 3 1) := fun _ z => do
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _)
    (.inl ((2 : Fin 3), .input fun _ => z.headD false))
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _) (.inr (dsboSlot0BroadcastQuery 3))
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _) (.inr (dsboSlot0AdvanceQuery 3))
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _) (.inr (dsboRecvQuery 3 1))
  let o ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _) (.inl ((2 : Fin 3), .query))
  pure (o.isSome || z.headD false)

private theorem dsboNetPollEnv₃_isPPT :
    dsboNetPollEnv₃.IsPPT (sfePartyPort 3 1 1)
      (maliciousGMWWordOfDolevStrongBitOTRealNetPort 3 1 1) := by
  let port := maliciousGMWWordOfDolevStrongBitOTRealNetPort 3 1 1
  let iE := WordInterface.exec (sfePartyPort 3 1 1) port
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_dsboInput_queryOn 3 hb 2) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (port.query (dsboSlot0BroadcastQuery 3))) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (port.query (dsboSlot0AdvanceQuery 3))) hlim
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (port.query (dsboRecvQuery 3 1))) hlim
  have hq₅ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfePartyPort 3 1 1).query ((2 : Fin 3), .query))) hlim
  have _ := (sfePartyPort 3 1 1).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfePartyPort 3 1 1).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.seq (hq₄.seq (hq₅.bind_with
    (second := fun e u => pure (((sfePartyPort 3 1 1).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn))))).congr fun _ _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [dsboNetPollEnv₃, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem dsboNetPollEnv₃_cost :
    HasPolyRequestCost (sfePartyPort 3 1 1)
      (maliciousGMWWordOfDolevStrongBitOTRealNetPort 3 1 1) dsboNetPollEnv₃ := by
  let port := maliciousGMWWordOfDolevStrongBitOTRealNetPort 3 1 1
  have _ := computable_dsboInput_queryOn 3 (enc := encProd encUnary encBits)
    (b := fun p : ℕ × List Bool => p.2.headD false) (by realize_ppt) 2
  exact ⟨fun p =>
      ((sfePartyPort 3 1 1).query ((2 : Fin 3), .input fun _ => p.2.headD false)).length + 1 +
      (((port.query (dsboSlot0BroadcastQuery 3)).length + 1) +
      (((port.query (dsboSlot0AdvanceQuery 3)).length + 1) +
      (((port.query (dsboRecvQuery 3 1)).length + 1) +
      ((((sfePartyPort 3 1 1).query ((2 : Fin 3), .query)).length + 1) + 0)))),
    by realize_ppt, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ =>
              (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Genuinely `(κ, z)`-scaling environment over `bitsPort`. -/
private def dsboScalingMsgEnv (n : ℕ) [NeZero n] :
    Environment n (SFEInput (BitString 1)) (SFEOutput (BitString 1)) (List Bool) (List Bool) :=
  fun κ z => do
    let _ ← ProbOracleComp.query (spec := execSpec n _ _ _ _)
      (.inl ((0 : Fin n), .input fun _ => z.headD false))
    let _ ← ProbOracleComp.query (spec := execSpec n _ _ _ _) (.inr (encUnary κ ++ z))
    let o ← ProbOracleComp.query (spec := execSpec n _ _ _ _) (.inl ((0 : Fin n), .query))
    pure (o.isSome || z.headD false)

private theorem dsboScalingMsgEnv_isPPT (n : ℕ) [NeZero n] :
    (dsboScalingMsgEnv n).IsPPT (sfePartyPort n 1 1) bitsPort := by
  let iE := WordInterface.exec (sfePartyPort n 1 1) bitsPort
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hsec : ComputableInPolyTime (fun e : EnvParam => encUnary e.secParam) encEnvParam encBits :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).comp (by fun_prop)
  have hmsg : ComputableInPolyTime (fun e : EnvParam => encUnary e.secParam ++ e.aux)
      encEnvParam encBits :=
    hsec.bitsAppend (by fun_prop)
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_dsboInput_queryOn n hb 0) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ()) hmsg hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfePartyPort n 1 1).query ((0 : Fin n), .query))) hlim
  have _ := (sfePartyPort n 1 1).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfePartyPort n 1 1).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.bind_with
    (second := fun e u => pure (((sfePartyPort n 1 1).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn))).congr fun _ _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [dsboScalingMsgEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem dsboScalingMsgEnv_cost (n : ℕ) [NeZero n] :
    HasPolyRequestCost (sfePartyPort n 1 1) bitsPort (dsboScalingMsgEnv n) := by
  have _ := computable_dsboInput_queryOn n (enc := encProd encUnary encBits)
    (b := fun p : ℕ × List Bool => p.2.headD false) (by realize_ppt) 0
  refine ⟨fun p =>
      ((sfePartyPort n 1 1).query ((0 : Fin n), .input fun _ => p.2.headD false)).length + 1 +
      (((bitsPort.query (encUnary p.1 ++ p.2)).length + 1) +
      ((((sfePartyPort n 1 1).query ((0 : Fin n), .query)).length + 1) + 0)),
    ?_, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩
  have hlen (p : ℕ × List Bool) :
      (bitsPort.query (encUnary p.1 ++ p.2)).length = p.1 + p.2.length := by
    change (encBits (encUnary p.1 ++ p.2)).length = _
    simp only [encBits_apply, List.length_append, encUnary_apply, List.length_replicate]
  simp only [hlen]
  realize_ppt

private theorem not_const_cost_dsboScalingMsgEnv (n : ℕ) [NeZero n] (M : ℕ) :
    (¬ ∀ κ, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort n 1 1) bitsPort).requestCost
        (dsboScalingMsgEnv n κ []) M) ∧
    (¬ ∀ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort n 1 1) bitsPort).requestCost
        (dsboScalingMsgEnv n 0 z) M) := by
  have step (κ : ℕ) (z : List Bool)
      (h : OracleComp.IsCostBounded (WordInterface.exec (sfePartyPort n 1 1) bitsPort).requestCost
        (dsboScalingMsgEnv n κ z) M) : κ + z.length + 1 ≤ M := by
    have h₁ := (OracleComp.IsCostBounded.liftBind_iff.mp h).2 none
    have h₂ := (OracleComp.IsCostBounded.liftBind_iff.mp h₁).1
    have hq : ((WordInterface.exec (sfePartyPort n 1 1) bitsPort).requestCost
        (.inr (.inr (encUnary κ ++ z)))) = κ + z.length + 1 := by
      change (encBits (encUnary κ ++ z)).length + 1 = _
      simp only [encBits_apply, List.length_append, encUnary_apply, List.length_replicate]
    omega
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hM := step M [] (h M)
    simp only [List.length_nil] at hM
    omega
  · have hM := step 0 (List.replicate M true) (h (List.replicate M true))
    simp only [List.length_replicate] at hM
    omega

/-- Environment feeding each control reply back as the next control request for `κ + 1` rounds. -/
private def dsboFeedbackEnv {n : ℕ} {In Out : Type} :
    Environment n In Out (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query (spec := execSpec n In Out (List Bool) (List Bool)) (.inr w))
    [true]
  pure true

private theorem dsboFeedbackEnv_isPPT {n : ℕ} {In Out : Type}
    {party : WordPort (Fin n × In) (Option Out)} :
    (dsboFeedbackEnv (n := n) (In := In) (Out := Out)).IsPPT party bitsPort := by
  let iE := WordInterface.exec party bitsPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : iE.Channel × List Bool => List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1) (by fun_prop) (ComputableInPolyTime.const [true])
    hstep (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun _ _ _ hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [dsboFeedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun _ => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem dsbo_two_pow_mul_le_of_repliesFitOn {n : ℕ} {In Out ιI : Type} {I : ιI → Type}
    {iI : WordInterface I} {party : WordPort (Fin n × In) (Option Out)}
    {M : Machine I (execSpec n In Out (List Bool) (List Bool))}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool → ProbOracleComp (execSpec n In Out (List Bool) (List Bool)) Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec party bitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec n In Out (List Bool) (List Bool)) (.inr u)) w >>= cont) s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := execSpec n In Out (List Bool) (List Bool))
      (.inr w) >>= _) = prog at hfit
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

private theorem not_adversaryCap_dsboFeedbackEnv {n : ℕ} {In Out NQ NR : Type}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NQ NR}
    {S : Adversary n (List Bool) (List Bool) NQ NR} (Cset : Finset (Fin n))
    (hS : ∀ κ w s, ∃ s', ((S κ Cset).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap party net bitsPort S Cset dsboFeedbackEnv := by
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
  obtain ⟨s₀, hs₀⟩ := (S κ Cset).init.eval.support_nonempty
  have h := dsbo_two_pow_mul_le_of_repliesFitOn (M := liftAdversary (S κ Cset)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

private theorem dsboDeliveredReply_injective (n : ℕ) :
    Function.Injective (fun k : ℕ =>
      ((.inr (.inr (.inr (.inr ⟨(0 : Fin (pairCount n + 2)),
        .inl (some (.delivered (some (List.replicate k true))))⟩)))) : DSBORealR n 1)) := by
  intro _ _ h
  have h₁ := eq_of_heq
    (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))).2
  have h₂ := BroadcastOutput.delivered.inj (Option.some.inj (Sum.inl.inj h₁))
  simpa using congrArg List.length (Option.some.inj h₂)

/-- Single-query environment polling party `i`'s SFE output and returning `Option.isSome`. -/
private def dsboPollOnceEnv (n : ℕ) (i : Fin n) {Q R : Type} :
    Environment n (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R :=
  fun _ _ => do
    let o ← queryParty i .query
    pure o.isSome

private theorem dsboPollOnceEnv_isPPT (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    (port : WordPort Q R) :
    (dsboPollOnceEnv n i).IsPPT (sfePartyPort n 1 1) port := by
  let iE := WordInterface.exec (sfePartyPort n 1 1) port
  have hq := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfePartyPort n 1 1).query (i, .query)))
    (show ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary by fun_prop)
  have _ := (sfePartyPort n 1 1).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfePartyPort n 1 1).replyDecoder.decode p.2).isSome)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (hq.bind_with
    (second := fun _ u => pure ((sfePartyPort n 1 1).replyDecoder.decode u).isSome)
    hfin.isOraclePPTOn).congr fun _ _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [dsboPollOnceEnv, queryParty, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.elim_inl]
    rfl

private theorem dsboPollOnceEnv_cost (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    (port : WordPort Q R) :
    HasPolyRequestCost (sfePartyPort n 1 1) port (dsboPollOnceEnv n i (Q := Q) (R := R)) :=
  ⟨fun _ => ((sfePartyPort n 1 1).query (i, .query)).length + 1 + 0, .const _, fun _ _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Broken protocol returning `some (.output fun _ => true)` on `.query` with no inputs given. -/
private def dsboPrematureSFE (n : ℕ) :
    Protocol n (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl (_, .query) => pure (some (.output fun _ => true))
        | .inl _ => pure none
        | .inr _ => pure (.inl ()) }

private theorem eval_dsboPollOnce_fsfe (n : ℕ)
    (C : Circuits.Circuit Circuits.Boolean.signature (n * 1) (n * 1))
    (Cset : Finset (Fin n)) {i : Fin n} (hi : i ∉ Cset)
    (S : ExecAdversary n (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor n) (SFEBackdoorReply n) (DSBORealQ n 1) (DSBORealR n 1))
    (κ : ℕ) (z : List Bool) :
    (exec (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol S Cset
      (dsboPollOnceEnv n i) κ z).eval = PMF.pure false := by
  let F := (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol
  let MI := execMachine F S κ Cset
  let s₀ : SFEState n (BitString 1) := {}
  let mk (sA : (S κ Cset).State) : MI.State := (sA, s₀)
  have hinit : MI.init.eval = (S κ Cset).init.eval.map mk := by
    change ((S κ Cset).init >>= fun sA => pure (sA, s₀)).eval = _
    rw [ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    rfl
  change (MI.run (dsboPollOnceEnv n i κ z)).eval = _
  rw [Machine.eval_run_eq_bind_closeEval, hinit, PMF.bind_map]
  refine Eq.trans (congrArg (PMF.bind (S κ Cset).init.eval) (funext fun sA => ?_))
    (PMF.bind_const _ _)
  have hs : (MI.handle (.inl (i, .query))).run (mk sA) = pure (none, mk sA) := by
    refine (execMachine_handle_inl_of_notMem F S κ Cset hi .query (mk sA)).trans ?_
    change (fun p : Option (SFEOutput (BitString 1)) × SFEState n (BitString 1) =>
      (p.1, (sA, p.2))) <$> ProbOracleComp.sample (pure (none, s₀)) = _
    rw [ProbOracleComp.sample_pure, map_pure]
    rfl
  dsimp only [Function.comp_apply, dsboPollOnceEnv, queryParty]
  rw [Machine.runFrom_bind, Machine.runFrom_query, hs, pure_bind, Machine.runFrom_pure,
    Machine.closeEval_pure, PMF.pure_map]
  rfl

-- 1. Computable bindings, `n = 0` port emptiness, and routed/unrouted port round-trips plus
-- slot-wire separation at `n = 1` (slots 0, 1) and `n = 3` (slots 0, 1, 2).
private example (R : Type) :
    let u₁ := maliciousGMWWordOfDolevStrongBitOTNetPort 1
    let p₁ := maliciousGMWWordOfDolevStrongBitOTRealNetPort 1 1 1
    let p₃ := maliciousGMWWordOfDolevStrongBitOTRealNetPort 3 1 1
    let e₀ : Fin (pairCount 3) := ⟨0, by decide⟩
    let q₁ : DSBORealQ 3 1 :=
      .inr (.inr (.inr (.sub (0 : Fin (pairCount 3 + 1)).succ (.inl (0, .queryCommit 0 2)))))
    let q₂ : DSBORealQ 3 1 := .inr (.inr (.inr (.sub e₀.succ.succ (.inr (.outer (.initR 0))))))
    let r₀ : DSBORealR 1 1 := .inr (.inr (.inr (.inr ⟨0, .inr (.inl .ack)⟩)))
    let r₂ : DSBORealR 3 1 := .inr (.inr (.inr (.inr ⟨e₀.succ.succ, .inr (.inl .ack)⟩)))
    dsboProto₃ = compose (maliciousGMWAuthHybrid 3 1 1 dsboAndOrCircuit₃)
        (authGMWWordProtocolOfDolevStrongBitOT 3 1 (gmwCap 3 1 1 dsboAndOrCircuit₃)) ∧
      dsboSim₃ = compSim (maliciousGMWAuthSim 3 1 1 dsboAndOrCircuit₃)
        (hybridSim (authGMWWordSimOfDolevStrongBitOT 3 1 (gmwCap 3 1 1 dsboAndOrCircuit₃))) ∧
      dsboCallSrc₃.adversary =
        (maliciousGMWWordOfDolevStrongBitOTThresholdSource 3 1 1 1 bitsPort).Eligible bitsPort ∧
      dsboExecCallSrc₃.adversary =
        (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource 3 1 1 1 bitsPort).Eligible
          bitsPort ∧
      dsboExecCallTgt₃.adversary =
        (maliciousGMWAuthExecCutTarget 3 1 1 dsboAndOrCircuit₃ bitsPort).Eligible bitsPort ∧
      IsEmpty (WordPort (Fin 0 × SFEInput (BitString 1)) R) ∧
      IsEmpty (WordPort (AuthGMWOfDolevStrongBitOTSubBackQ 0 0) R) ∧
      u₁.queryDecoder.decode (u₁.query (.inl ())) = .inl () ∧
      p₁.queryDecoder.decode (p₁.query (dsboSlot0AdvanceQuery 1)) = dsboSlot0AdvanceQuery 1 ∧
      p₁.replyDecoder.decode (p₁.reply r₀) = r₀ ∧
      p₃.queryDecoder.decode (p₃.query (dsboSlot0BroadcastQuery 3)) = dsboSlot0BroadcastQuery 3 ∧
      p₃.queryDecoder.decode (p₃.query q₁) = q₁ ∧
      p₃.queryDecoder.decode (p₃.query q₂) = q₂ ∧
      p₃.replyDecoder.decode (p₃.reply r₂) = r₂ ∧
      p₃.query (dsboSlot0AdvanceQuery 3) ≠ p₃.query q₁ ∧
      p₃.query q₁ ≠ p₃.query q₂ := by
  intro u₁ p₁ p₃ e₀ q₁ q₂ r₀ r₂
  refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨fun p => (p.queryDecoder.decode []).1.elim0⟩,
    ⟨fun p => (multiDSFullNetQEquiv 0 (p.queryDecoder.decode [])).1.sender.elim0⟩,
    Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _,
    Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _,
    Decoder.decode_enc _ _, fun h => ?_, fun h => ?_⟩
  · have hi := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (p₃.query.injective h)))
    injection hi with hj
    exact absurd (congrArg Fin.val hj) (by decide)
  · have hi := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (p₃.query.injective h)))
    injection hi with hj
    exact absurd (congrArg Fin.val hj) (by decide)

-- 2. Polymorphic call-indexed `ConcreteEmulates` and asymptotic `EmulatesOn` (uncapped and
-- `execCut`) plus zero-width / zero-output strict-PPT certificates.
private example (n t wIn wOut : ℕ) [NeZero n]
    (C : Circuits.Circuit Circuits.Boolean.signature (n * wIn) (n * wOut))
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (maliciousGMWWordOfDolevStrongBitOTThresholdCallSource n t wIn wOut control)
      (maliciousGMWWordCallTarget n wIn wOut control)
      (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol (fun _ q => q)
      (maliciousGMWWordOfDolevStrongBitOTErr n wIn wOut C) ∧
    Computational.EmulatesOn (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfDolevStrongBitOTThresholdSource n t wIn wOut control)
      (maliciousGMWAuthTarget n wIn wOut Q R)
      (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol ∧
    Computational.ConcreteEmulates
      (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdCallSource n t wIn wOut control)
      (maliciousGMWAuthExecCutCallTarget n wIn wOut C control)
      (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol (fun _ q => q)
      (maliciousGMWWordOfDolevStrongBitOTErr n wIn wOut C) ∧
    Computational.EmulatesOn (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource n t wIn wOut control)
      (maliciousGMWAuthExecCutTarget n wIn wOut C control)
      (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol ∧
    (maliciousGMWWordProtocolOfDolevStrongBitOT 4 2 0 0 (dsboEmptyOutCircuit 4 0)).IsPPT
      (sfePartyPort 4 0 0) (maliciousGMWWordOfDolevStrongBitOTNetPort 4) ∧
    (maliciousGMWWordSimOfDolevStrongBitOT 2 0 1 0 (dsboEmptyOutCircuit 2 1)).IsPPT
      (gmwAuthIdealNetPort 2 1 0) (maliciousGMWWordOfDolevStrongBitOTRealNetPort 2 1 0) :=
  ⟨maliciousGMWWordOfDolevStrongBitOT_concreteEmulates_of_syncBarrier_of_card_le
      n t wIn wOut C control,
    maliciousGMWWordOfDolevStrongBitOT_emulatesOn_admissible_of_syncBarrier_of_card_le
      n t wIn wOut C control,
    maliciousGMWWordOfDolevStrongBitOT_execCut_concreteEmulates_of_syncBarrier_of_card_le
      n t wIn wOut C control,
    maliciousGMWWordOfDolevStrongBitOT_emulatesOn_execCut_admissible_of_syncBarrier_of_card_le
      n t wIn wOut C control,
    maliciousGMWWordProtocolOfDolevStrongBitOT_isPPT_of_fixedFinite 4 2 0 0
      (dsboEmptyOutCircuit 4 0),
    maliciousGMWWordSimOfDolevStrongBitOT_isPPT_of_fixedFinite 2 0 1 0 (dsboEmptyOutCircuit 2 1)⟩

-- 3. Exact `n ≤ 1` equalities (arbitrary `A` and `dummyAdversary`) and dual-slot expansion at
-- `n = 0` and `n = 3` (above-threshold `{0, 1}` at `t = 1`).
private example (t : ℕ) (C : Circuits.Circuit Circuits.Boolean.signature (1 * 1) (1 * 1))
    (Cset : Finset (Fin 1)) (κ : ℕ) (z : List Bool) {Q R : Type}
    (A₁ : ExecAdversary 1 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ 1) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR 1) Q R)
    (Z₁ : Environment 1 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R)
    (Z₁' : Environment 1 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (DSBORealQ 1 1) (DSBORealR 1 1))
    (Z₀ : Environment 0 (SFEInput (BitString 1)) (SFEOutput (BitString 0))
      (DSBORealQ 0 1) (DSBORealR 0 0)) :
    let port := maliciousGMWWordOfDolevStrongBitOTRealNetPort 1 1 1
    let π := maliciousGMWWordProtocolOfDolevStrongBitOT 1 t 1 1 C
    let F := (fsfe (MPC.circuitFunctionality 1 1 1 C)).toProtocol
    let S := maliciousGMWWordSimOfDolevStrongBitOT 1 t 1 1 C
    let D₁ := dummyAdversary 1 (DSBORealQ 1 1) (DSBORealR 1 1)
    let cap₀ := gmwCap 0 1 0 (dsboEmptyOutCircuit 0 1)
    let cap₃ := gmwCap 3 1 1 dsboAndOrCircuit₃
    π.IsPPT (sfePartyPort 1 1 1) (maliciousGMWWordOfDolevStrongBitOTNetPort 1) ∧
    S.IsPPT (gmwAuthIdealNetPort 1 1 1) port ∧
    (maliciousGMWWordOfDolevStrongBitOTThresholdSource 1 t 1 1 port).Eligible port D₁ ∧
    (exec π A₁ Cset Z₁ κ z).eval = (exec F (compSim S A₁) Cset Z₁ κ z).eval ∧
    (exec π D₁ Cset Z₁' κ z).eval = (exec F S Cset Z₁' κ z).eval ∧
    (exec (maliciousGMWWordProtocolOfDolevStrongBitOT 0 0 1 0 (dsboEmptyOutCircuit 0 1))
        (dummyAdversary 0 _ _) ∅ Z₀ κ z).eval =
      (exec (compose (maliciousGMWAuthHybrid 0 1 0 (dsboEmptyOutCircuit 0 1))
        (composeHetFamily (authGMWHybridWordOfBC 0 cap₀)
          (singleSlotProto (SubIn := AuthGMWBCSubIn 0) (SubOut := AuthGMWBCSubOut 0)
            (compose (multiDSHybrid 0 0 (authGMWBCCap 0 cap₀) multiBCBitMsgCap)
              (fMultiSyncSigWord 0 1 (authGMWBCCap 0 cap₀) multiBCBitMsgCap).toProtocol)
            (singleSlotProto (SubIn := AuthGMWSubIn 0) (SubOut := AuthGMWSubOut 0)
              (composeHetFamily (multiHComHybridWordOfBC 0 (authGMWMultiCap 0 cap₀))
                (singleSlotProto (SubIn := MultiHComBCSubIn 0) (SubOut := MultiHComBCSubOut 0)
                  (compose (multiDSHybrid 0 0 (multiHComBCCap 0 (authGMWMultiCap 0 cap₀))
                      multiHComBCMsgCap)
                    (fMultiSyncSigWord 0 1 (multiHComBCCap 0 (authGMWMultiCap 0 cap₀))
                      multiHComBCMsgCap).toProtocol)
                  (multiHComPairSubsOfBitOT 0 (authGMWMultiCap 0 cap₀))))
              fun e => (hComMulWordProtocolOfBitOT (authGMWPairCap cap₀)).embedPair
                (pair0 e) (pair1 e) (pair0_ne_pair1 e)))))
        (dummyAdversary 0 _ _) ∅ Z₀ κ z).eval ∧
    (exec dsboProto₃ (dummyAdversary 3 _ _) {0, 1} dsboNetPollEnv₃ κ z).eval =
      (exec (compose (maliciousGMWAuthHybrid 3 1 1 dsboAndOrCircuit₃)
        (composeHetFamily (authGMWHybridWordOfBC 3 cap₃)
          (singleSlotProto (SubIn := AuthGMWBCSubIn 3) (SubOut := AuthGMWBCSubOut 3)
            (compose (multiDSHybrid 3 1 (authGMWBCCap 3 cap₃) multiBCBitMsgCap)
              (fMultiSyncSigWord 3 2 (authGMWBCCap 3 cap₃) multiBCBitMsgCap).toProtocol)
            (singleSlotProto (SubIn := AuthGMWSubIn 3) (SubOut := AuthGMWSubOut 3)
              (composeHetFamily (multiHComHybridWordOfBC 3 (authGMWMultiCap 3 cap₃))
                (singleSlotProto (SubIn := MultiHComBCSubIn 3) (SubOut := MultiHComBCSubOut 3)
                  (compose (multiDSHybrid 3 1 (multiHComBCCap 3 (authGMWMultiCap 3 cap₃))
                      multiHComBCMsgCap)
                    (fMultiSyncSigWord 3 2 (multiHComBCCap 3 (authGMWMultiCap 3 cap₃))
                      multiHComBCMsgCap).toProtocol)
                  (multiHComPairSubsOfBitOT 3 (authGMWMultiCap 3 cap₃))))
              fun e => (hComMulWordProtocolOfBitOT (authGMWPairCap cap₃)).embedPair
                (pair0 e) (pair1 e) (pair0_ne_pair1 e)))))
        (dummyAdversary 3 _ _) {0, 1} dsboNetPollEnv₃ κ z).eval :=
  ⟨maliciousGMWWordProtocolOfDolevStrongBitOT_isPPT_of_fixedFinite 1 t 1 1 C,
    maliciousGMWWordSimOfDolevStrongBitOT_isPPT_of_fixedFinite 1 t 1 1 C,
    maliciousGMWWordOfDolevStrongBitOTThresholdSource_eligible_dummy 1 t 1 1,
    eval_exec_maliciousGMWWordOfDolevStrongBitOT_eq_of_le_one le_rfl t 1 1 C A₁ Cset Z₁ κ z,
    eval_exec_maliciousGMWWordOfDolevStrongBitOT_dummy_eq_of_le_one le_rfl t 1 1 C Cset Z₁' κ z,
    eval_exec_maliciousGMWWordProtocolOfDolevStrongBitOT_eq_compose 0 0 1 0
      (dsboEmptyOutCircuit 0 1) (dummyAdversary 0 _ _) ∅ Z₀ κ z,
    eval_exec_maliciousGMWWordProtocolOfDolevStrongBitOT_eq_compose 3 1 1 1 dsboAndOrCircuit₃
      (dummyAdversary 3 _ _) {0, 1} dsboNetPollEnv₃ κ z⟩

-- 4. Sharp error-bound ordering (`0` at `n = 0`, `empty/univ < base < total < 1` at `n = 3`),
-- pointwise general/exact/empty/univ bounds, and negligibility.
private example (n t wIn wOut : ℕ)
    (C : Circuits.Circuit Circuits.Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) Q R)
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (A₃ : ExecAdversary 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ 3) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR 3) Q R)
    (Z₃ : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R)
    (κ q : ℕ) (z : List Bool)
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary {1} A₃ Z₃ 52 z) 4) :
    let cap := gmwCap 3 1 1 dsboAndOrCircuit₃
    maliciousGMWWordOfDolevStrongBitOTErr 0 1 0 (dsboEmptyOutCircuit 0 1) κ q = 0 ∧
    (0 : ℝ≥0) < (pairCount 3 : ℝ≥0) *
      ((mulExtCap (authGMWPairCap (gmwCap 3 1 1 dsboAndOrCircuit₃)) 52 : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ 52) ∧
    (pairCount 3 : ℝ≥0) *
      ((mulExtCap (authGMWPairCap (gmwCap 3 1 1 dsboAndOrCircuit₃)) 52 : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ 52) <
      authGMWOfBitOTBaseErr 3 (gmwCap 3 1 1 dsboAndOrCircuit₃) 52 ∧
    authGMWOfBitOTBaseErr 3 (gmwCap 3 1 1 dsboAndOrCircuit₃) 52 <
      maliciousGMWWordOfDolevStrongBitOTErr 3 1 1 dsboAndOrCircuit₃ 52 4 ∧
    maliciousGMWWordOfDolevStrongBitOTErr 3 1 1 dsboAndOrCircuit₃ 52 4 < 1 ∧
    advantage dsboProto₃ (fsfe (MPC.circuitFunctionality 3 1 1 dsboAndOrCircuit₃)).toProtocol
        A₃ (compSim dsboSim₃ A₃) {1} Z₃ 52 z ≤
      maliciousGMWWordOfDolevStrongBitOTErr 3 1 1 dsboAndOrCircuit₃ 52 4 ∧
    advantage dsboProto₃ (fsfe (MPC.circuitFunctionality 3 1 1 dsboAndOrCircuit₃)).toProtocol
        A₃ (compSim dsboSim₃ A₃) {0} Z₃ 52 z ≤ authGMWOfBitOTBaseErr 3 cap 52 ∧
    advantage (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C)
        (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
        (compSim (maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C) A) ∅ Z κ z ≤
      (pairCount n : ℝ≥0) *
        ((mulExtCap (authGMWPairCap (gmwCap n wIn wOut C)) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) ∧
    advantage (maliciousGMWWordProtocolOfDolevStrongBitOT n t wIn wOut C)
        (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
        (compSim (maliciousGMWWordSimOfDolevStrongBitOT n t wIn wOut C) A) Finset.univ Z κ z ≤
      (pairCount n : ℝ≥0) *
        ((mulExtCap (authGMWPairCap (gmwCap n wIn wOut C)) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) ∧
    Negligible (fun k =>
      maliciousGMWWordOfDolevStrongBitOTErr 0 1 0 (dsboEmptyOutCircuit 0 1) k (k + 1)) ∧
    Negligible (fun k =>
      maliciousGMWWordOfDolevStrongBitOTErr 3 1 1 dsboAndOrCircuit₃ k (k + 1)) := by
  have hp0 : pairCount 0 = 0 := by decide
  have hqPoly : PolynomiallyBounded (fun k : ℕ => k + 1) := by fun_prop
  have hd0 : ∀ i j : Fin 3, i < j → j ∈ ({0} : Finset (Fin 3)) → i ∈ ({0} : Finset (Fin 3)) :=
    fun i j hij hj => absurd (Finset.mem_singleton.mp hj ▸ hij) (not_lt_of_ge (Nat.zero_le _))
  exact ⟨by
      simp only [maliciousGMWWordOfDolevStrongBitOTErr, authGMWOfBCBitOTErr,
        authGMWOfBitOTBaseErr, authGMWBitOTComErr, authGMWOfHCom2OTBaseErr, authGMWWordErr, hp0,
        Nat.zero_sub, mul_zero, zero_mul, Nat.cast_zero, add_zero],
    dsboErr_52_4_bounds.1, dsboErr_52_4_bounds.2.1, dsboErr_52_4_bounds.2.2.1,
    dsboErr_52_4_bounds.2.2.2,
    advantage_maliciousGMWWordOfDolevStrongBitOT_compSim_le 3 1 1 1 dsboAndOrCircuit₃ A₃
      (.inl (by decide)) Z₃ 52 4 z hq,
    advantage_maliciousGMWWordOfDolevStrongBitOT_compSim_le_of_exact 3 1 1 1 dsboAndOrCircuit₃ A₃
      (.inl (by decide)) hd0 Z₃ 52 z,
    advantage_maliciousGMWWordOfDolevStrongBitOT_compSim_le_of_empty_or_univ n t wIn wOut C A
      (.inl rfl) Z κ z,
    advantage_maliciousGMWWordOfDolevStrongBitOT_compSim_le_of_empty_or_univ n t wIn wOut C A
      (.inr rfl) Z κ z,
    negligible_maliciousGMWWordOfDolevStrongBitOTErr 0 1 0 (dsboEmptyOutCircuit 0 1) hqPoly,
    negligible_maliciousGMWWordOfDolevStrongBitOTErr 3 1 1 dsboAndOrCircuit₃ hqPoly⟩

private noncomputable abbrev dsboPort₃ := maliciousGMWWordOfDolevStrongBitOTRealNetPort 3 1 1

/-- Shared asymptotic positive non-vacuity closeout at `n = 3` on `dsboAndOrCircuit₃`. -/
private theorem dsboAsymCloseout₃ (t : ℕ) (Cset : Finset (Fin 3))
    (hC : Cset.card ≤ t ∨ Cset = Finset.univ)
    (hdown : ∀ i j : Fin 3, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) _ _)
    (hZ : Z.IsPPT (sfePartyPort 3 1 1) dsboPort₃)
    (hcost : HasPolyRequestCost (sfePartyPort 3 1 1) dsboPort₃ Z) :
    (maliciousGMWAuthTarget 3 1 1 (DSBORealQ 3 1) (DSBORealR 3 1)).Tests
      (sfePartyPort 3 1 1) dsboPort₃
      (maliciousGMWWordSimOfDolevStrongBitOT 3 t 1 1 dsboAndOrCircuit₃) Cset Z ∧
    (maliciousGMWAuthTarget 3 1 1 (DSBORealQ 3 1) (DSBORealR 3 1)).Tests
      (sfePartyPort 3 1 1) dsboPort₃
      (compSim (maliciousGMWWordSimOfDolevStrongBitOT 3 t 1 1 dsboAndOrCircuit₃)
        (dummyAdversary 3 _ _)) Cset Z ∧
    (maliciousGMWAuthExecCutTarget 3 1 1 dsboAndOrCircuit₃ dsboPort₃).Tests
      (sfePartyPort 3 1 1) dsboPort₃
      (maliciousGMWWordSimOfDolevStrongBitOT 3 t 1 1 dsboAndOrCircuit₃) Cset Z ∧
    (maliciousGMWAuthExecCutTarget 3 1 1 dsboAndOrCircuit₃ dsboPort₃).Tests
      (sfePartyPort 3 1 1) dsboPort₃
      (compSim (maliciousGMWWordSimOfDolevStrongBitOT 3 t 1 1 dsboAndOrCircuit₃)
        (dummyAdversary 3 _ _)) Cset Z ∧
    Computational.ExecCap (sfePartyPort 3 1 1) (maliciousGMWWordOfDolevStrongBitOTNetPort 3)
      dsboPort₃ (maliciousGMWWordProtocolOfDolevStrongBitOT 3 t 1 1 dsboAndOrCircuit₃)
      (dummyAdversary 3 _ _) Cset Z ∧
    IsPPT encBool (fun κ z =>
      exec (fsfe (MPC.circuitFunctionality 3 1 1 dsboAndOrCircuit₃)).toProtocol
        (maliciousGMWWordSimOfDolevStrongBitOT 3 t 1 1 dsboAndOrCircuit₃) Cset Z κ z) ∧
    IsPPT encBool (fun κ z =>
      exec (fsfe (MPC.circuitFunctionality 3 1 1 dsboAndOrCircuit₃)).toProtocol
        (compSim (maliciousGMWWordSimOfDolevStrongBitOT 3 t 1 1 dsboAndOrCircuit₃)
          (dummyAdversary 3 _ _)) Cset Z κ z) ∧
    IsPPT encBool (fun κ z =>
      exec (maliciousGMWWordProtocolOfDolevStrongBitOT 3 t 1 1 dsboAndOrCircuit₃)
        (dummyAdversary 3 _ _) Cset Z κ z) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled
        (exec (maliciousGMWWordProtocolOfDolevStrongBitOT 3 t 1 1 dsboAndOrCircuit₃)
          (dummyAdversary 3 _ _) Cset Z) dsboUnaryDraw κ)
      (Computational.sampled
        (exec (fsfe (MPC.circuitFunctionality 3 1 1 dsboAndOrCircuit₃)).toProtocol
          (maliciousGMWWordSimOfDolevStrongBitOT 3 t 1 1 dsboAndOrCircuit₃) Cset Z)
        dsboUnaryDraw κ)) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled
        (exec (maliciousGMWWordProtocolOfDolevStrongBitOT 3 t 1 1 dsboAndOrCircuit₃)
          (dummyAdversary 3 _ _) Cset Z) dsboUnaryDraw κ)
      (Computational.sampled
        (exec (fsfe (MPC.circuitFunctionality 3 1 1 dsboAndOrCircuit₃)).toProtocol
          (compSim (maliciousGMWWordSimOfDolevStrongBitOT 3 t 1 1 dsboAndOrCircuit₃)
            (dummyAdversary 3 _ _)) Cset Z) dsboUnaryDraw κ)) := by
  have hD := maliciousGMWWordOfDolevStrongBitOTThresholdSource_eligible_dummy 3 t 1 1
  have hZu : (maliciousGMWWordOfDolevStrongBitOTThresholdSource 3 t 1 1 dsboPort₃).Tests
      (sfePartyPort 3 1 1) dsboPort₃ (dummyAdversary 3 _ _) Cset Z := ⟨hZ, hC, .inl hdown⟩
  have hZe : (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource 3 t 1 1 dsboPort₃).Tests
      (sfePartyPort 3 1 1) dsboPort₃ (dummyAdversary 3 _ _) Cset Z := ⟨hZ, hC, hcost⟩
  have hdu := maliciousGMWWordOfDolevStrongBitOT_dummyWitness_of_syncBarrier_of_card_le
    3 t 1 1 dsboAndOrCircuit₃
  have hgu := maliciousGMWWordOfDolevStrongBitOT_admissibleWitness_of_syncBarrier_of_card_le
    3 t 1 1 dsboAndOrCircuit₃ dsboPort₃ hD
  have hd := maliciousGMWWordOfDolevStrongBitOT_execCut_dummy_witness_of_syncBarrier_of_card_le
    3 t 1 1 dsboAndOrCircuit₃
  have ha :=
    maliciousGMWWordOfDolevStrongBitOT_execCut_admissible_witness_of_syncBarrier_of_card_le
      3 t 1 1 dsboAndOrCircuit₃ dsboPort₃ hD
  exact ⟨hdu.carry Cset Z hZu, hgu.carry Cset Z hZu, hd.carry Cset Z hZe, ha.carry Cset Z hZe,
    execCap_maliciousGMWWordProtocolOfDolevStrongBitOT_of_cost 3 t 1 1 dsboAndOrCircuit₃
      hD.1 hD.2.requestCostBounded Cset Z hcost,
    hd.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex (sfeInputPort 1 1))
      (fsfe_circuitFunctionality_isPPT_of_fixedFinite 3 1 1 dsboAndOrCircuit₃).toProtocol hZe,
    isPPT_ideal_exec_maliciousGMWWordOfDolevStrongBitOT_of_cost 3 t 1 1 dsboAndOrCircuit₃
      hD.1 hD.2.requestCostBounded Cset hZ hcost,
    isPPT_real_exec_maliciousGMWWordOfDolevStrongBitOT_of_cost 3 t 1 1 dsboAndOrCircuit₃
      hD.1 hD.2.requestCostBounded Cset hZ hcost,
    hd.close Cset Z hZe dsboUnaryDraw dsboUnaryDraw_isPPTOn,
    ha.close Cset Z hZe dsboUnaryDraw dsboUnaryDraw_isPPTOn⟩

/-- Shared call-indexed concrete non-vacuity closeout at `n = 3` on `dsboAndOrCircuit₃`. -/
private theorem dsboCallCloseout₃ (t : ℕ) (Cset : Finset (Fin 3))
    (hC : Cset.card ≤ t ∨ Cset = Finset.univ)
    (hdown : ∀ i j : Fin 3, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) _ _)
    (hZ : Z.IsPPT (sfePartyPort 3 1 1) dsboPort₃)
    (hcost : HasPolyRequestCost (sfePartyPort 3 1 1) dsboPort₃ Z) :
    (maliciousGMWAuthExecCutCallTarget 3 1 1 dsboAndOrCircuit₃ dsboPort₃).tester 52 4
      (compSim (maliciousGMWWordSimOfDolevStrongBitOT 3 t 1 1 dsboAndOrCircuit₃)
        (dummyAdversary 3 _ _)) Cset Z dsboUnaryDraw ∧
    Game.advantage
      (Computational.sampled
        (exec (maliciousGMWWordProtocolOfDolevStrongBitOT 3 t 1 1 dsboAndOrCircuit₃)
          (dummyAdversary 3 _ _) Cset Z) dsboUnaryDraw 52)
      (Computational.sampled
        (exec (fsfe (MPC.circuitFunctionality 3 1 1 dsboAndOrCircuit₃)).toProtocol
          (compSim (maliciousGMWWordSimOfDolevStrongBitOT 3 t 1 1 dsboAndOrCircuit₃)
            (dummyAdversary 3 _ _)) Cset Z) dsboUnaryDraw 52) ≤
        maliciousGMWWordOfDolevStrongBitOTErr 3 1 1 dsboAndOrCircuit₃ 52 4 := by
  have hD := maliciousGMWWordOfDolevStrongBitOTThresholdSource_eligible_dummy 3 t 1 1
  have hZe : (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource 3 t 1 1 dsboPort₃).Tests
      (sfePartyPort 3 1 1) dsboPort₃ (dummyAdversary 3 _ _) Cset Z := ⟨hZ, hC, hcost⟩
  have hgc := maliciousGMWWordOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le
    3 t 1 1 dsboAndOrCircuit₃ dsboPort₃ hD
  have hec :=
    maliciousGMWWordOfDolevStrongBitOT_execCut_concreteWitness_of_syncBarrier_of_card_le
      3 t 1 1 dsboAndOrCircuit₃ dsboPort₃ hD
  exact ⟨hec.carry 52 4 Cset Z dsboUnaryDraw ⟨hZe, .inl hdown⟩,
    hgc.bound 52 4 Cset Z dsboUnaryDraw ⟨hC, .inl hdown⟩⟩

-- 5. Instantiate `dsboCloseout₃` at `t = 1` (`∅`, `{0}`, `Finset.univ`) and non-downward-closed
-- `{1}` with call-indexed `ConcreteWitness` at `(3, 1, {1})`.
private example :
    (maliciousGMWWordOfDolevStrongBitOTThresholdCallSource 3 1 1 1 dsboPort₃).tester 52 5
        (dummyAdversary 3 _ _) {1} dsboNetPollEnv₃ dsboUnaryDraw ∧
      (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdCallSource 3 1 1 1 dsboPort₃).tester 52 5
        (dummyAdversary 3 _ _) {1} dsboNetPollEnv₃ dsboUnaryDraw ∧
      ¬ (maliciousGMWWordOfDolevStrongBitOTThresholdCallSource 3 1 1 1 dsboPort₃).tester 52 0
          (dummyAdversary 3 _ _) {1} dsboNetPollEnv₃ dsboUnaryDraw ∧
      ¬ (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdCallSource 3 1 1 1 dsboPort₃).tester
          52 0 (dummyAdversary 3 _ _) {1} dsboNetPollEnv₃ dsboUnaryDraw ∧
      Game.advantage
        (Computational.sampled
          (exec (maliciousGMWWordProtocolOfDolevStrongBitOT 3 1 1 1 dsboAndOrCircuit₃)
            (dummyAdversary 3 _ _) {1} dsboNetPollEnv₃) dsboUnaryDraw 52)
        (Computational.sampled
          (exec (fsfe (MPC.circuitFunctionality 3 1 1 dsboAndOrCircuit₃)).toProtocol
            (compSim (maliciousGMWWordSimOfDolevStrongBitOT 3 1 1 1 dsboAndOrCircuit₃)
              (dummyAdversary 3 _ _)) {1} dsboNetPollEnv₃) dsboUnaryDraw 52) ≤
          maliciousGMWWordOfDolevStrongBitOTErr 3 1 1 dsboAndOrCircuit₃ 52 5 ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled
          (exec (maliciousGMWWordProtocolOfDolevStrongBitOT 3 1 1 1 dsboAndOrCircuit₃)
            (dummyAdversary 3 _ _) {1} dsboNetPollEnv₃) dsboUnaryDraw κ)
        (Computational.sampled
          (exec (fsfe (MPC.circuitFunctionality 3 1 1 dsboAndOrCircuit₃)).toProtocol
            (compSim (maliciousGMWWordSimOfDolevStrongBitOT 3 1 1 1 dsboAndOrCircuit₃)
              (dummyAdversary 3 _ _)) {1} dsboNetPollEnv₃) dsboUnaryDraw κ)) := by
  have hD := maliciousGMWWordOfDolevStrongBitOTThresholdSource_eligible_dummy 3 1 1 1
  have hC1 : ({1} : Finset (Fin 3)).card ≤ 1 ∨ ({1} : Finset (Fin 3)) = Finset.univ :=
    .inl (by decide)
  have hq5 : ∀ z ∈ (dsboUnaryDraw 52).eval.support,
      ProbOracleComp.IsQueryBounded
        (absorbAdversary {1} (dummyAdversary 3 _ _) dsboNetPollEnv₃ 52 z) 5 := by
    intro z _
    rw [absorbAdversary_dummy]
    have hq : OracleComp.IsQueryBounded (dsboNetPollEnv₃ 52 z) 5 :=
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ =>
              (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
    exact hq.of_le fun op => by cases op <;> simp
  have hnot0 : ¬ (∀ z ∈ (dsboUnaryDraw 52).eval.support,
      ProbOracleComp.IsQueryBounded
        (absorbAdversary {1} (dummyAdversary 3 _ _) dsboNetPollEnv₃ 52 z) 0) := by
    intro h
    have hq0 := h (encUnary 52) (by simp [dsboUnaryDraw])
    rw [absorbAdversary_dummy] at hq0
    exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp hq0).1 (by simp)
  have hnotDown : ¬ ∀ i j : Fin 3, i < j → j ∈ ({1} : Finset (Fin 3)) →
      i ∈ ({1} : Finset (Fin 3)) := fun h => by
    have := h 0 1 (by decide) (by decide)
    exact absurd this (by decide)
  have hZe : (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource 3 1 1 1 dsboPort₃).Tests
      (sfePartyPort 3 1 1) dsboPort₃ (dummyAdversary 3 _ _) {1} dsboNetPollEnv₃ :=
    ⟨dsboNetPollEnv₃_isPPT, hC1, dsboNetPollEnv₃_cost⟩
  have hec :=
    maliciousGMWWordOfDolevStrongBitOT_execCut_concreteWitness_of_syncBarrier_of_card_le
      3 1 1 1 dsboAndOrCircuit₃ dsboPort₃ hD
  have ha :=
    maliciousGMWWordOfDolevStrongBitOT_execCut_admissible_witness_of_syncBarrier_of_card_le
      3 1 1 1 dsboAndOrCircuit₃ dsboPort₃ hD
  exact ⟨⟨hC1, .inr hq5⟩, ⟨hZe, .inr hq5⟩, fun h => h.2.elim hnotDown hnot0,
    fun h => h.2.elim hnotDown hnot0,
    hec.bound 52 5 {1} dsboNetPollEnv₃ dsboUnaryDraw ⟨hZe, .inr hq5⟩,
    ha.close {1} dsboNetPollEnv₃ hZe dsboUnaryDraw dsboUnaryDraw_isPPTOn⟩

private example :=
  And.intro (dsboAsymCloseout₃ 1 ∅ (.inl (by decide)) (fun _ _ _ h => absurd h (by simp))
    dsboNetPollEnv₃ dsboNetPollEnv₃_isPPT dsboNetPollEnv₃_cost) <|
    And.intro (dsboAsymCloseout₃ 1 {0} (.inl (by decide)) (fun _ _ hij hj =>
      absurd (Finset.mem_singleton.mp hj ▸ hij) (not_lt_of_ge (Nat.zero_le _)))
      dsboNetPollEnv₃ dsboNetPollEnv₃_isPPT dsboNetPollEnv₃_cost) <|
      And.intro (dsboAsymCloseout₃ 1 Finset.univ (.inr rfl) (fun _ _ _ _ => Finset.mem_univ _)
        dsboNetPollEnv₃ dsboNetPollEnv₃_isPPT dsboNetPollEnv₃_cost) <|
        And.intro (dsboCallCloseout₃ 1 ∅ (.inl (by decide)) (fun _ _ _ h => absurd h (by simp))
          dsboNetPollEnv₃ dsboNetPollEnv₃_isPPT dsboNetPollEnv₃_cost) <|
          And.intro (dsboCallCloseout₃ 1 {0} (.inl (by decide)) (fun _ _ hij hj =>
            absurd (Finset.mem_singleton.mp hj ▸ hij) (not_lt_of_ge (Nat.zero_le _)))
            dsboNetPollEnv₃ dsboNetPollEnv₃_isPPT dsboNetPollEnv₃_cost)
            (dsboCallCloseout₃ 1 Finset.univ (.inr rfl) (fun _ _ _ _ => Finset.mem_univ _)
              dsboNetPollEnv₃ dsboNetPollEnv₃_isPPT dsboNetPollEnv₃_cost)

-- 6. Threshold rejection at `(3, 1, {0, 1})` and `(2, 0, {0})` across all four source profiles,
-- threshold-free real-side `ExecCap` for an arbitrary (non-PPT-assumed) pure environment, and
-- `PMF.pure false` execution evaluation at `n = 1, Cset = ∅`.
private example (f : ℕ → List Bool → Bool) (κ : ℕ) (z : List Bool) :
    let p₃ := maliciousGMWWordOfDolevStrongBitOTRealNetPort 3 1 1
    let p₂ := maliciousGMWWordOfDolevStrongBitOTRealNetPort 2 1 1
    let D₁ := dummyAdversary 1 (DSBORealQ 1 1) (DSBORealR 1 1)
    let D₃ := dummyAdversary 3 (DSBORealQ 3 1) (DSBORealR 3 1)
    let D₂ := dummyAdversary 2 (DSBORealQ 2 1) (DSBORealR 2 1)
    let Zpure : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (DSBORealQ 3 1) (DSBORealR 3 1) := fun k w => pure (f k w)
    ¬ (maliciousGMWWordOfDolevStrongBitOTThresholdSource 3 1 1 1 p₃).Tests (sfePartyPort 3 1 1) p₃
        D₃ {0, 1} dsboNetPollEnv₃ ∧
    ¬ (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource 3 1 1 1 p₃).Tests
        (sfePartyPort 3 1 1) p₃ D₃ {0, 1} dsboNetPollEnv₃ ∧
    ¬ (maliciousGMWWordOfDolevStrongBitOTThresholdCallSource 3 1 1 1 p₃).tester 60 5
        D₃ {0, 1} dsboNetPollEnv₃ dsboUnaryDraw ∧
    ¬ (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdCallSource 3 1 1 1 p₃).tester 60 5
        D₃ {0, 1} dsboNetPollEnv₃ dsboUnaryDraw ∧
    ¬ (maliciousGMWWordOfDolevStrongBitOTThresholdSource 2 0 1 1 p₂).Tests (sfePartyPort 2 1 1) p₂
        D₂ {0} (dsboPollOnceEnv 2 1) ∧
    Computational.ExecCap (sfePartyPort 3 1 1) (maliciousGMWWordOfDolevStrongBitOTNetPort 3) p₃
        dsboProto₃ D₃ {0, 1} Zpure ∧
    (exec (maliciousGMWWordProtocolOfDolevStrongBitOT 1 0 1 1 dsboIdAndCircuit₁) D₁ ∅
      (dsboPollOnceEnv 1 0) κ z).eval = PMF.pure false := by
  intro p₃ p₂ D₁ D₃ D₂ Zpure
  have hD₃ := maliciousGMWWordOfDolevStrongBitOTThresholdSource_eligible_dummy 3 1 1 1
  have hbad₃ : ¬ (({0, 1} : Finset (Fin 3)).card ≤ 1 ∨
      ({0, 1} : Finset (Fin 3)) = Finset.univ) := by decide
  have hbad₂ : ¬ (({0} : Finset (Fin 2)).card ≤ 0 ∨
      ({0} : Finset (Fin 2)) = Finset.univ) := by decide
  exact ⟨fun h => hbad₃ h.2.1, fun h => hbad₃ h.2.1, fun h => hbad₃ h.1, fun h => hbad₃ h.1.2.1,
    fun h => hbad₂ h.2.1,
    execCap_maliciousGMWWordProtocolOfDolevStrongBitOT_of_cost 3 1 1 1 dsboAndOrCircuit₃
      hD₃.1 hD₃.2.requestCostBounded {0, 1} Zpure
      ⟨fun _ => 0, .const 0, fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩,
    (eval_exec_maliciousGMWWordOfDolevStrongBitOT_dummy_eq_of_le_one le_rfl 0 1 1
      dsboIdAndCircuit₁ ∅ (dsboPollOnceEnv 1 0) κ z).trans
      (eval_dsboPollOnce_fsfe 1 dsboIdAndCircuit₁ ∅ (by decide) _ κ z)⟩

-- 7. Non-steady adversary (`bcStashAdv`) + genuinely `(κ, z)`-scaling environment
-- (`dsboScalingMsgEnv`) at `n = 3` (all `Cset`, including above-threshold `{0, 1}` at `t = 1`) and
-- `n = 1` (`t = 0`, all `Cset`).
private theorem dsboStash_accepted (n t : ℕ) [NeZero n]
    (C : Circuits.Circuit Circuits.Boolean.signature (n * 1) (n * 1))
    (Cset : Finset (Fin n)) (M : ℕ) :
    let port := maliciousGMWWordOfDolevStrongBitOTRealNetPort n 1 1
    let A : ExecAdversary n (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)
        (List Bool) (List Bool) :=
      bcStashAdv port (dsboSlot0BroadcastQuery n)
    ¬ SteadyAdversaryAdmissible port bitsPort A ∧
    ¬ (maliciousGMWWordOfDolevStrongBitOTThresholdSource n t 1 1 bitsPort).Eligible bitsPort A ∧
    ¬ (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource n t 1 1 bitsPort).Eligible
        bitsPort A ∧
    (¬ ∀ κ, OracleComp.IsCostBounded
      (WordInterface.exec (sfePartyPort n 1 1) bitsPort).requestCost
      (dsboScalingMsgEnv n κ []) M) ∧
    (¬ ∀ z, OracleComp.IsCostBounded
      (WordInterface.exec (sfePartyPort n 1 1) bitsPort).requestCost
      (dsboScalingMsgEnv n 0 z) M) ∧
    Computational.ExecCap (sfePartyPort n 1 1) (maliciousGMWWordOfDolevStrongBitOTNetPort n)
      bitsPort (maliciousGMWWordProtocolOfDolevStrongBitOT n t 1 1 C) A Cset
      (dsboScalingMsgEnv n) ∧
    IsPPT encBool (fun κ z => exec (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol
      (compSim (maliciousGMWWordSimOfDolevStrongBitOT n t 1 1 C) A) Cset
      (dsboScalingMsgEnv n) κ z) ∧
    IsPPT encBool (fun κ z => exec (maliciousGMWWordProtocolOfDolevStrongBitOT n t 1 1 C) A Cset
      (dsboScalingMsgEnv n) κ z) := by
  intro port A
  have hnot : ¬ SteadyAdversaryAdmissible port bitsPort A :=
    not_steady_bcStashAdv port _ (dsboDeliveredReply_injective n)
  have hA : A.IsPPT port bitsPort := bcStashAdv_isPPT port _
  have hAcost : AdversaryRequestCostBounded port bitsPort A := bcStashAdv_cost port _
  have hZ := dsboScalingMsgEnv_isPPT n
  have hcost := dsboScalingMsgEnv_cost n
  have hscale := not_const_cost_dsboScalingMsgEnv n M
  exact ⟨hnot, fun h => hnot h.2, fun h => hnot h.2, hscale.1, hscale.2,
    execCap_maliciousGMWWordProtocolOfDolevStrongBitOT_of_cost n t 1 1 C hA hAcost Cset _ hcost,
    isPPT_ideal_exec_maliciousGMWWordOfDolevStrongBitOT_of_cost n t 1 1 C hA hAcost Cset hZ hcost,
    isPPT_real_exec_maliciousGMWWordOfDolevStrongBitOT_of_cost n t 1 1 C hA hAcost Cset hZ hcost⟩

private example (Cset : Finset (Fin 3)) (M : ℕ) :=
  dsboStash_accepted 3 1 dsboAndOrCircuit₃ Cset M

private example (Cset : Finset (Fin 1)) (M : ℕ) :=
  dsboStash_accepted 1 0 dsboIdAndCircuit₁ Cset M

-- 8. Echo-doubling `#10521` separation at `n = 3` (`t = 1, {0}` and `t = 2, Cset`) and `n = 1`
-- (`t = 0, Cset`).
private theorem dsboEchoDoubling_separation (n t : ℕ) [NeZero n]
    (C : Circuits.Circuit Circuits.Boolean.signature (n * 1) (n * 1))
    (Cset : Finset (Fin n)) (hC : Cset.card ≤ t ∨ Cset = Finset.univ)
    (hdown : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) :
    let port := maliciousGMWWordOfDolevStrongBitOTRealNetPort n 1 1
    let A := bcDoublingAdv n port
    let π := maliciousGMWWordProtocolOfDolevStrongBitOT n t 1 1 C
    let F := (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol
    let S := compSim (maliciousGMWWordSimOfDolevStrongBitOT n t 1 1 C) A
    (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource n t 1 1 bitsPort).Eligible bitsPort
        A ∧
    (maliciousGMWWordOfDolevStrongBitOTThresholdSource n t 1 1 bitsPort).Tests (sfePartyPort n 1 1)
        bitsPort A Cset dsboFeedbackEnv ∧
    Computational.Witness (sfePartyPort n 1 1) bitsPort
        (maliciousGMWWordOfDolevStrongBitOTThresholdSource n t 1 1 bitsPort)
        (maliciousGMWAuthTarget n 1 1 (List Bool) (List Bool)) π F A S ∧
    S.IsPPT (gmwAuthIdealNetPort n 1 1) bitsPort ∧
    (maliciousGMWAuthTarget n 1 1 (List Bool) (List Bool)).Tests (sfePartyPort n 1 1) bitsPort
        S Cset dsboFeedbackEnv ∧
    ¬ Computational.ExecCap (sfePartyPort n 1 1) (maliciousGMWWordOfDolevStrongBitOTNetPort n)
        bitsPort π A Cset dsboFeedbackEnv ∧
    ¬ Computational.AdversaryCap (sfePartyPort n 1 1) (gmwAuthIdealNetPort n 1 1) bitsPort
        S Cset dsboFeedbackEnv ∧
    ¬ Computational.ExecCap (sfePartyPort n 1 1) (sfeBackPort n) bitsPort
        F S Cset dsboFeedbackEnv ∧
    ¬ (maliciousGMWAuthExecCutTarget n 1 1 C bitsPort).Tests (sfePartyPort n 1 1) bitsPort
        S Cset dsboFeedbackEnv ∧
    ¬ (maliciousGMWAuthExecCutCallTarget n 1 1 C bitsPort).tester 60 0 S Cset dsboFeedbackEnv
        dsboUnaryDraw ∧
    ¬ (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource n t 1 1 bitsPort).Tests
        (sfePartyPort n 1 1) bitsPort A Cset dsboFeedbackEnv ∧
    ¬ (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdCallSource n t 1 1 bitsPort).tester 60 0 A
        Cset dsboFeedbackEnv dsboUnaryDraw ∧
    ¬ Nonempty (Computational.Witness (sfePartyPort n 1 1) bitsPort
        (maliciousGMWWordOfDolevStrongBitOTThresholdSource n t 1 1 bitsPort)
        (maliciousGMWAuthExecCutTarget n 1 1 C bitsPort) π F A S) := by
  intro port A π F S
  have hA : (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource n t 1 1 bitsPort).Eligible
      bitsPort A := ⟨bcDoublingAdv_isPPT n port, bcDoublingAdv_steady n port⟩
  have hUncappedZ : (maliciousGMWWordOfDolevStrongBitOTThresholdSource n t 1 1 bitsPort).Tests
      (sfePartyPort n 1 1) bitsPort A Cset dsboFeedbackEnv :=
    ⟨dsboFeedbackEnv_isPPT, hC, .inl hdown⟩
  have hnoReal : ¬ Computational.AdversaryCap (sfePartyPort n 1 1) port bitsPort A Cset
      dsboFeedbackEnv := not_adversaryCap_dsboFeedbackEnv Cset fun _ _ s => ⟨s, rfl⟩
  have hnoIdeal : ¬ Computational.AdversaryCap (sfePartyPort n 1 1) (gmwAuthIdealNetPort n 1 1)
      bitsPort S Cset dsboFeedbackEnv :=
    not_adversaryCap_dsboFeedbackEnv Cset fun _ _ s => ⟨s, by
      simp only [S, compSim, Machine.comp, A, bcDoublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩
  have hrej : ¬ (maliciousGMWAuthExecCutTarget n 1 1 C bitsPort).Tests
      (sfePartyPort n 1 1) bitsPort S Cset dsboFeedbackEnv := fun h => hnoIdeal h.2.1
  exact ⟨hA, hUncappedZ,
    maliciousGMWWordOfDolevStrongBitOT_admissibleWitness_of_syncBarrier_of_card_le
      n t 1 1 C bitsPort hA,
    isPPT_compSim_maliciousGMWWordSimOfDolevStrongBitOT_of_fixedFinite n t 1 1 C hA.2,
    ⟨dsboFeedbackEnv_isPPT, trivial⟩, fun h => hnoReal h.1, hnoIdeal, fun h => hnoIdeal h.1, hrej,
    hrej,
    fun h => hrej
      ((maliciousGMWWordOfDolevStrongBitOT_execCut_admissible_witness_of_syncBarrier_of_card_le
        n t 1 1 C bitsPort hA).carry Cset dsboFeedbackEnv h),
    fun h => hrej
      ((maliciousGMWWordOfDolevStrongBitOT_execCut_concreteWitness_of_syncBarrier_of_card_le
        n t 1 1 C bitsPort hA).carry 60 0 Cset dsboFeedbackEnv dsboUnaryDraw h),
    fun ⟨w⟩ => hrej (w.carry Cset dsboFeedbackEnv hUncappedZ)⟩

private example :=
  dsboEchoDoubling_separation 3 1 dsboAndOrCircuit₃ {0} (.inl (by decide)) fun _ _ hij hj =>
    absurd (Finset.mem_singleton.mp hj ▸ hij) (not_lt_of_ge (Nat.zero_le _))

private example (Cset : Finset (Fin 1)) :=
  dsboEchoDoubling_separation 1 0 dsboIdAndCircuit₁ Cset (card_le_pred_or_eq_univ Cset)
    fun i j hij _ => absurd (Fin.ext (by omega) : i = j) (ne_of_lt hij)

-- 9. Broken-protocol refutation: `dsboPrematureSFE 3` achieves advantage `1` against every
-- simulator at `(3, 1, {0})`, refuting all four `EmulatesOn` / `ConcreteEmulates` theorems.
private example :
    let port := maliciousGMWWordOfDolevStrongBitOTRealNetPort 3 1 1
    let F := (fsfe (MPC.circuitFunctionality 3 1 1 dsboAndOrCircuit₃)).toProtocol
    ¬ Computational.EmulatesOn (sfePartyPort 3 1 1) port
        (maliciousGMWWordOfDolevStrongBitOTThresholdSource 3 1 1 1 port)
        (maliciousGMWAuthTarget 3 1 1 _ _) (dsboPrematureSFE 3) F ∧
    ¬ Computational.EmulatesOn (sfePartyPort 3 1 1) port
        (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdSource 3 1 1 1 port)
        (maliciousGMWAuthExecCutTarget 3 1 1 dsboAndOrCircuit₃ port) (dsboPrematureSFE 3) F ∧
    ¬ Computational.ConcreteEmulates
        (maliciousGMWWordOfDolevStrongBitOTThresholdCallSource 3 1 1 1 port)
        (maliciousGMWWordCallTarget 3 1 1 port) (dsboPrematureSFE 3) F (fun _ q => q)
        (maliciousGMWWordOfDolevStrongBitOTErr 3 1 1 dsboAndOrCircuit₃) ∧
    ¬ Computational.ConcreteEmulates
        (maliciousGMWWordOfDolevStrongBitOTExecCutThresholdCallSource 3 1 1 1 port)
        (maliciousGMWAuthExecCutCallTarget 3 1 1 dsboAndOrCircuit₃ port) (dsboPrematureSFE 3) F
        (fun _ q => q) (maliciousGMWWordOfDolevStrongBitOTErr 3 1 1 dsboAndOrCircuit₃) := by
  intro port F
  have h1 : (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
  have hC : ({0} : Finset (Fin 3)).card ≤ 1 ∨ ({0} : Finset (Fin 3)) = Finset.univ :=
    .inl (by decide)
  have hdown : ∀ i j : Fin 3, i < j → j ∈ ({0} : Finset (Fin 3)) → i ∈ ({0} : Finset (Fin 3)) :=
    fun _ _ hij hj => absurd (Finset.mem_singleton.mp hj ▸ hij) (not_lt_of_ge (Nat.zero_le _))
  have hD := maliciousGMWWordOfDolevStrongBitOTThresholdSource_eligible_dummy 3 1 1 1
  have hZ := dsboPollOnceEnv_isPPT 3 1 port
  have hcost := dsboPollOnceEnv_cost 3 1 port
  have hforge (κ : ℕ) (z : List Bool) :
      (exec (dsboPrematureSFE 3) (dummyAdversary 3 _ _) {0} (dsboPollOnceEnv 3 1) κ z).eval =
        PMF.pure true := by
    let MF := corruptRouter ({0} : Finset (Fin 3)) (dsboPrematureSFE 3 κ {0})
    let u₀ : MF.State := ()
    have hs : (MF.handle (.inl (1, .query))).run u₀ =
        pure (some (.output fun _ => true), u₀) :=
      congrFun (congrArg StateT.run
        (corruptRouter_handle_inl_of_notMem {0} (dsboPrematureSFE 3 κ {0}) h1 .query)) ()
    rw [exec_dummyAdversary]
    change (MF.run (dsboPollOnceEnv 3 1 κ z)).eval = _
    rw [Machine.eval_run_eq_bind_closeEval,
      show MF.init.eval = PMF.pure u₀ from ProbComp.eval_pure _, PMF.pure_bind]
    dsimp only [dsboPollOnceEnv, queryParty]
    rw [Machine.runFrom_bind, Machine.runFrom_query, hs, pure_bind, Machine.runFrom_pure,
      Machine.closeEval_pure, PMF.pure_map]
    rfl
  have hadv (S : ExecAdversary 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor 3) (SFEBackdoorReply 3) (DSBORealQ 3 1) (DSBORealR 3 1)) (κ : ℕ) :
      Game.advantage
        (Computational.sampled
          (exec (dsboPrematureSFE 3) (dummyAdversary 3 _ _) {0} (dsboPollOnceEnv 3 1))
          dsboUnaryDraw κ)
        (Computational.sampled (exec F S {0} (dsboPollOnceEnv 3 1)) dsboUnaryDraw κ) = 1 := by
    simp only [Computational.sampled, dsboUnaryDraw, ProbComp.eval_pure, PMF.pure_bind,
      hforge, F, eval_dsboPollOnce_fsfe 3 dsboAndOrCircuit₃ {0} h1 S]
    simp [Game.advantage, Game.succProbability]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, w⟩ := h _ hD
    exact not_negligible_const one_ne_zero (negligible_of_le
      (w.close {0} _ ⟨hZ, hC, .inl hdown⟩ dsboUnaryDraw dsboUnaryDraw_isPPTOn)
      fun κ => (hadv S κ).ge)
  · obtain ⟨S, w⟩ := h _ hD
    exact not_negligible_const one_ne_zero (negligible_of_le
      (w.close {0} _ ⟨hZ, hC, hcost⟩ dsboUnaryDraw dsboUnaryDraw_isPPTOn)
      fun κ => (hadv S κ).ge)
  · obtain ⟨S, w⟩ := h _ hD
    have hle := w.bound 52 4 {0} (dsboPollOnceEnv 3 1) dsboUnaryDraw ⟨hC, .inl hdown⟩
    rw [hadv S 52] at hle
    exact not_lt_of_ge hle dsboErr_52_4_bounds.2.2.2
  · obtain ⟨S, w⟩ := h _ hD
    have hle := w.bound 52 4 {0} (dsboPollOnceEnv 3 1) dsboUnaryDraw ⟨⟨hZ, hC, hcost⟩, .inl hdown⟩
    rw [hadv S 52] at hle
    exact not_lt_of_ge hle dsboErr_52_4_bounds.2.2.2

end CslibFrontierTests.Crypto.UCMaliciousGMWWordOfDolevStrongBitOT

/-!
## Polynomial-time `fsfePolyTime` over threshold Dolev–Strong (#1212, #5285, #10521)

Direct tests for `witness_fsfeCircuitFamily_fsfePolyTime` (`PolyTimeSFE`) and
`exists_maliciousGMWOfDolevStrong_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le`
(`PolyTimeSFEDolevStrong`).
-/

namespace CslibFrontierTests.Crypto.UCPolyTimeSFEDolevStrong

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Encoding Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCMultiHComExecCut (bitsPort)
open CslibFrontierTests.Crypto.UCAuthGMWWordOfBCExecCut
  (bcStashAdv bcStashAdv_isPPT bcStashAdv_cost not_steady_bcStashAdv
    bcDoublingAdv bcDoublingAdv_isPPT bcDoublingAdv_steady)
open CslibFrontierTests.Crypto.UCMaliciousGMWWordOfDolevStrongBitOT
  (dsboUnaryDraw dsboUnaryDraw_isPPTOn dsboFeedbackEnv dsboFeedbackEnv_isPPT
    not_adversaryCap_dsboFeedbackEnv)
open scoped NNReal

private def ptWidth (κ : ℕ) : ℕ := κ + 1

private theorem ptWidth_polyTime : ComputableInPolyTime ptWidth encUnary encUnary := by
  unfold ptWidth
  fun_prop

/-- Cyclic `(κ + 1)`-bit block shift across `n` parties, scaling both input and output widths. -/
private def ptShift : ℕ × List Bool → List Bool :=
  fun p => p.2.drop (p.1 + 1) ++ p.2.take (p.1 + 1)

private theorem ptShift_polyTime :
    ComputableInPolyTime ptShift (encProd encUnary encBits) encBits := by
  have hk : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + 1)
      (encProd encUnary encBits) encUnary := by
    have _ := ComputableInPolyTime.fst encUnary encBits
    realize_ppt
  have hx := ComputableInPolyTime.snd encUnary encBits
  exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsDropWithInput hx hk)
    (ComputableInPolyTime.bitsTakeWithInput hx hk)

/-- Asymmetric function mapping `(κ + 1)`-bit inputs to a single negated head bit. -/
private def ptNotHead : ℕ × List Bool → List Bool :=
  fun p => [!p.2.headD false]

private theorem ptNotHead_polyTime :
    ComputableInPolyTime ptNotHead (encProd encUnary encBits) encBits := by
  unfold ptNotHead
  realize_ppt

private abbrev PTDSQuery (n : ℕ) :=
  RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongRealQ n)

private abbrev PTDSReply (n : ℕ) :=
  RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongRealR n)

private def ptSlot0Broadcast (n : ℕ) [NeZero n] : PTDSQuery n :=
  .inr (.inr (.inr (.sub 0 (.inl (0, (⟨0, 0⟩, .broadcast [true]))))))

private theorem ptSfeInput_polyTime (n : ℕ) [NeZero n] :
    ComputableInPolyTime (fun p : ℕ × List Bool =>
        (sfeFamilyPartyPort n).query (0, .input (List.replicate (p.1 + 1) (p.2.headD false))))
      (encProd encUnary encBits) encBits := by
  have hk : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + 1)
      (encProd encUnary encBits) encUnary := by
    have _ := ComputableInPolyTime.fst encUnary encBits
    realize_ppt
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
      (encProd encUnary encBits) encBool := by
    realize_ppt
  have hbits : ComputableInPolyTime (fun p : ℕ × List Bool =>
      List.replicate (p.1 + 1) (p.2.headD false)) (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.ite hb ((ComputableInPolyTime.bitsReplicate true).comp hk)
      ((ComputableInPolyTime.bitsReplicate false).comp hk)).of_enc_eq fun p => by
        cases p.2.headD false <;> rfl
  exact ((ComputableInPolyTime.const (encOut := encFinEnum (Fin n)) (0 : Fin n)).prod
    (((ComputableInPolyTime.optionSome encBits).comp hbits).of_enc_eq
      (encD := sfeFamilyInputPort.query)
      (g := fun p : ℕ × List Bool => .input (List.replicate (p.1 + 1) (p.2.headD false)))
      fun _ => rfl)).encoding_comp

/-- Interactive `(κ, z)`-dependent environment submitting a `(κ + 1)`-bit input, sending a
Dolev–Strong slot-`0` broadcast query, and polling party `0`'s SFE output. -/
private def ptNetPollEnv (n : ℕ) [NeZero n] :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) (PTDSQuery n) (PTDSReply n) :=
  fun κ z => do
    let _ ← ProbOracleComp.query (spec := execSpec n _ _ (PTDSQuery n) (PTDSReply n))
      (.inl (0, .input (List.replicate (κ + 1) (z.headD false))))
    let _ ← ProbOracleComp.query (spec := execSpec n _ _ (PTDSQuery n) (PTDSReply n))
      (.inr (ptSlot0Broadcast n))
    let o ← ProbOracleComp.query (spec := execSpec n _ _ (PTDSQuery n) (PTDSReply n))
      (.inl (0, .query))
    pure o.isSome

private theorem ptNetPollEnv_isPPT (n : ℕ) [NeZero n] :
    (ptNetPollEnv n).IsPPT (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfDolevStrongRealNetPort n) := by
  let net := maliciousGMWCircuitFamilyOfDolevStrongRealNetPort n
  let iE := WordInterface.exec (sfeFamilyPartyPort n) net
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hp : ComputableInPolyTime (fun e : EnvParam => (e.secParam, e.aux))
      encEnvParam (encProd encUnary encBits) :=
    (show ComputableInPolyTime EnvParam.secParam encEnvParam encUnary by fun_prop).prod
      (show ComputableInPolyTime EnvParam.aux encEnvParam encBits by fun_prop)
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    ((ptSfeInput_polyTime n).comp hp) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (net.query (ptSlot0Broadcast n))) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfeFamilyPartyPort n).query (0, .query))) hlim
  have _ := (sfeFamilyPartyPort n).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfeFamilyPartyPort n).replyDecoder.decode p.2).isSome)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.bind_with
    (second := fun _ u => pure ((sfeFamilyPartyPort n).replyDecoder.decode u).isSome)
    hfin.isOraclePPTOn))).congr fun _ _ o t => by
      apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
      simp only [ptNetPollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
        Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
      rfl

private theorem ptNetPollEnv_cost (n : ℕ) [NeZero n] :
    HasPolyRequestCost (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfDolevStrongRealNetPort n) (ptNetPollEnv n) := by
  let net := maliciousGMWCircuitFamilyOfDolevStrongRealNetPort n
  have _ := ptSfeInput_polyTime n
  exact ⟨fun p =>
      ((sfeFamilyPartyPort n).query
        (0, .input (List.replicate (p.1 + 1) (p.2.headD false)))).length + 1 +
      ((net.query (ptSlot0Broadcast n)).length + 1 +
      (((sfeFamilyPartyPort n).query (0, .query)).length + 1 + 0)),
    by realize_ppt, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

/-- Control-port environment sending a genuinely `(κ, z)`-scaling word to `bitsPort`. -/
private def ptScaleCtrlEnv (n : ℕ) :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) (List Bool) (List Bool) :=
  fun κ z => do
    let w ← ProbOracleComp.query (spec := execSpec n _ _ (List Bool) (List Bool))
      (.inr (List.replicate (κ + 1) true ++ z))
    pure (w.headD false)

private theorem ptScaleCtrlEnv_isPPT (n : ℕ) [NeZero n] :
    (ptScaleCtrlEnv n).IsPPT (sfeFamilyPartyPort n) bitsPort := by
  let iE := WordInterface.exec (sfeFamilyPartyPort n) bitsPort
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hmsg : ComputableInPolyTime
      (fun e : EnvParam => List.replicate (e.secParam + 1) true ++ e.aux)
      encEnvParam encBits := by realize_ppt
  have hq := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ()) hmsg hlim
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool => p.2.headD false)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (hq.bind_with (second := fun _ u => pure (u.headD false)) hfin.isOraclePPTOn).congr
    fun _ _ o t => by
      apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
      simp only [ptScaleCtrlEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
        Sum.map_inr, Sum.elim_inr, bitsPort, Decoder.bits]
      rfl

private theorem ptScaleCtrlEnv_cost (n : ℕ) [NeZero n] :
    HasPolyRequestCost (sfeFamilyPartyPort n) bitsPort (ptScaleCtrlEnv n) :=
  ⟨fun p => (List.replicate (p.1 + 1) true ++ p.2).length + 1 + 0, by realize_ppt, fun _ _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

-- 1. Direct check of `witness_fsfeCircuitFamily_fsfePolyTime` (`PolyTimeSFE`): transports
-- `maliciousGMWCircuitFamilyExecCutTarget` to `Profile.execCut` of `fsfePolyTime` without changing
-- the simulator, for every strict-PPT simulator and request-cost-bounded environment.
private def ptNotCircuit : Circuit Boolean.signature (1 * 1) (1 * 1) :=
  Circuit.oneGate .not _root_.id

private theorem ptNotCircuit_eval :
    ∀ x j, ptNotCircuit.eval Boolean.interpretation x j =
      ((List.ofFn x).map not).getD j.val false := by decide

private example {Q R : Type} (ctl : WordPort Q R)
    (S : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 1) (SFEBackdoorReply 1) Q R)
    (hS : S.IsPPT (sfeFamilyIdealNetPort 1) ctl) (Cset : Finset (Fin 1))
    (Z : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R)
    (hZ : Z.IsPPT (sfeFamilyPartyPort 1) ctl)
    (hcost : HasPolyRequestCost (sfeFamilyPartyPort 1) ctl Z) :
    let F : ℕ × List Bool → List Bool := fun p => p.2.map not
    (Computational.Profile.execCut (sfeFamilyPartyPort 1) (sfeBackPort 1) ctl
      (fsfePolyTime 1 (fun _ => 1) (fun _ => 1) F).toProtocol).Tests
      (sfeFamilyPartyPort 1) ctl S Cset Z ∧
    Computational.Close
      (exec (fsfeCircuitFamily 1 (fun _ => 1) (fun _ => 1) fun _ => ptNotCircuit).toProtocol
        S Cset Z)
      (exec (fsfePolyTime 1 (fun _ => 1) (fun _ => 1) F).toProtocol S Cset Z) := by
  intro F
  have w := witness_fsfeCircuitFamily_fsfePolyTime (n := 1) (wIn := fun _ => 1)
    (wOut := fun _ => 1) (C := fun _ => ptNotCircuit) (F := F) (fun _ => ptNotCircuit_eval) hS
  have hcap : (maliciousGMWCircuitFamilyExecCutTarget 1 (fun _ => 1) (fun _ => 1)
      (fun _ => ptNotCircuit) ctl).Tests (sfeFamilyPartyPort 1) ctl S Cset Z :=
    ⟨hZ, execCap_fsfeCircuitFamily_of_cost 1 (fun _ => ptNotCircuit) (.const 1) hS Cset hcost⟩
  exact ⟨w.carry Cset Z hcap, w.close Cset Z hcap⟩

-- 2. Positive 3-party scaling-width (`wIn = wOut = κ + 1`) threshold instantiation at `(3, 1)`:
-- exercises compiled circuit uniformity, real `IsPPT`, dummy-adversary `Profile.execCut` witness
-- (`carry`, `close`, and `isPPT_ideal_exec`) across `∅`, non-downward-closed `{1}`, and full
-- corruption `Finset.univ`, both `EmulatesOn` conclusions over an arbitrary control port, closed
-- real/ideal `IsPPT` laws, and slot-`0` local `DolevStrong.fMultiSyncSigWord` expansion.
private example {Q R : Type} (ctl : WordPort Q R) (κ : ℕ) (z : List Bool) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * ptWidth κ) (3 * ptWidth κ),
      let π := maliciousGMWCircuitFamilyProtocolOfDolevStrong 3 1 ptWidth ptWidth C
      let D := maliciousGMWCircuitFamilySimOfDolevStrong 3 1 ptWidth ptWidth C
      let ideal := (fsfePolyTime 3 ptWidth ptWidth ptShift).toProtocol
      let net := maliciousGMWCircuitFamilyOfDolevStrongRealNetPort 3
      let cap := gmwCircuitFamilyCap 3 ptWidth ptWidth C
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      π.IsPPT (sfeFamilyPartyPort 3)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (authGMWOfDolevStrongRealNetPort 3)) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 3) ctl
        (maliciousGMWCircuitFamilyOfDolevStrongThresholdSource 3 1 ctl)
        (maliciousGMWCircuitFamilyTarget 3 Q R) π ideal ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 3) ctl
        (maliciousGMWCircuitFamilyOfDolevStrongExecCutThresholdSource 3 1 ctl)
        (Computational.Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3) ctl ideal)
        π ideal ∧
      (∀ Cset : Finset (Fin 3), Cset = ∅ ∨ Cset = {1} ∨ Cset = Finset.univ →
        Computational.ExecCap (sfeFamilyPartyPort 3) (sfeBackPort 3) net ideal D Cset
          (ptNetPollEnv 3) ∧
        Computational.Close (exec π (dummyAdversary 3 _ _) Cset (ptNetPollEnv 3))
          (exec ideal D Cset (ptNetPollEnv 3)) ∧
        IsPPT encBool (fun k w => exec ideal D Cset (ptNetPollEnv 3) k w) ∧
        IsPPT encBool (fun k w => exec π (dummyAdversary 3 _ _) Cset (ptNetPollEnv 3) k w) ∧
        IsPPT encBool (fun k w =>
          exec ideal (compSim D (dummyAdversary 3 _ _)) Cset (ptNetPollEnv 3) k w)) ∧
      (exec π (dummyAdversary 3 _ _) {0, 1} (ptNetPollEnv 3) κ z).eval =
        (exec (compose (maliciousGMWCircuitFamilyHybrid 3 ptWidth ptWidth C)
          (composeHetFamily (authGMWHybridWordOfBC 3 cap)
            (singleSlotProto (SubIn := AuthGMWBCSubIn 3) (SubOut := AuthGMWBCSubOut 3)
              (compose (DolevStrong.multiDSHybrid 3 1 (authGMWBCCap 3 cap) multiBCBitMsgCap)
                (DolevStrong.fMultiSyncSigWord 3 2 (authGMWBCCap 3 cap)
                  multiBCBitMsgCap).toProtocol)
              (authGMWSubFamilyWord 3 cap))))
          (dummyAdversary 3 _ _) {0, 1} (ptNetPollEnv 3) κ z).eval := by
  obtain ⟨C, hcode, hπ, hdummy, hctl⟩ :=
    exists_maliciousGMWOfDolevStrong_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le
      3 1 ptWidth_polyTime ptWidth_polyTime ptShift_polyTime
  let net := maliciousGMWCircuitFamilyOfDolevStrongRealNetPort 3
  have hd := maliciousGMWCircuitFamilyOfDolevStrongThresholdSource_eligible_dummy 3 1
  have hF := fsfePolyTime_isPPT 3 (ComputableInPolyTime.unary_to_binary.comp ptWidth_polyTime)
    ptWidth_polyTime ptShift_polyTime
  obtain ⟨huncap, hexec, -⟩ := hctl ctl
  obtain ⟨-, -, hclosed⟩ := hctl net
  refine ⟨C, hcode, hπ, huncap, hexec, fun Cset hC => ?_,
    eval_exec_maliciousGMWCircuitFamilyProtocolOfDolevStrong_eq_compose 3 1 ptWidth ptWidth C
      (dummyAdversary 3 _ _) {0, 1} (ptNetPollEnv 3) κ z⟩
  have hthresh : Cset.card ≤ 1 ∨ Cset = Finset.univ := by
    rcases hC with rfl | rfl | rfl
    · exact .inl (by decide)
    · exact .inl (by decide)
    · exact .inr rfl
  have hz : (maliciousGMWCircuitFamilyOfDolevStrongExecCutThresholdSource 3 1 net).Tests
      (sfeFamilyPartyPort 3) net (dummyAdversary 3 _ _) Cset (ptNetPollEnv 3) :=
    ⟨ptNetPollEnv_isPPT 3, hthresh, ptNetPollEnv_cost 3⟩
  exact ⟨(hdummy.carry Cset _ hz).2, hdummy.close Cset _ hz,
    hdummy.isPPT_ideal_exec rfl (fun h => h.2)
      (WordPort.computable_partyIndex sfeFamilyInputPort) hF.toProtocol hz,
    hclosed _ hd.1 hd.2.requestCostBounded Cset _ (ptNetPollEnv_isPPT 3) (ptNetPollEnv_cost 3)⟩

-- 3. Boundary checks: `n = 1, t = 0` with asymmetric widths `(κ + 1 → 1)` on `ptNotHead`, and
-- full-coverage `t = n - 1` at `(3, 2)` on `ptShift` (covering every `Cset : Finset (Fin 3)`).
private example :
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (1 * ptWidth κ) (1 * 1),
      let π := maliciousGMWCircuitFamilyProtocolOfDolevStrong 1 0 ptWidth (fun _ => 1) C
      let D := maliciousGMWCircuitFamilySimOfDolevStrong 1 0 ptWidth (fun _ => 1) C
      let ideal := (fsfePolyTime 1 ptWidth (fun _ => 1) ptNotHead).toProtocol
      ∀ Cset : Finset (Fin 1),
        Computational.Close (exec π (dummyAdversary 1 _ _) Cset (ptNetPollEnv 1))
          (exec ideal D Cset (ptNetPollEnv 1))) ∧
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * ptWidth κ) (3 * ptWidth κ),
      let π := maliciousGMWCircuitFamilyProtocolOfDolevStrong 3 2 ptWidth ptWidth C
      let D := maliciousGMWCircuitFamilySimOfDolevStrong 3 2 ptWidth ptWidth C
      let ideal := (fsfePolyTime 3 ptWidth ptWidth ptShift).toProtocol
      ∀ Cset : Finset (Fin 3),
        Computational.ExecCap (sfeFamilyPartyPort 3) (sfeBackPort 3)
          (maliciousGMWCircuitFamilyOfDolevStrongRealNetPort 3) ideal D Cset (ptNetPollEnv 3) ∧
        Computational.Close (exec π (dummyAdversary 3 _ _) Cset (ptNetPollEnv 3))
          (exec ideal D Cset (ptNetPollEnv 3))) := by
  obtain ⟨C₁, -, -, hd₁, -⟩ :=
    exists_maliciousGMWOfDolevStrong_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le
      1 0 ptWidth_polyTime (.const 1) ptNotHead_polyTime
  obtain ⟨C₃, -, -, hd₃, -⟩ :=
    exists_maliciousGMWOfDolevStrong_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le
      3 2 ptWidth_polyTime ptWidth_polyTime ptShift_polyTime
  refine ⟨⟨C₁, fun Cset => hd₁.close Cset _
      ⟨ptNetPollEnv_isPPT 1, DolevStrong.card_le_pred_or_eq_univ Cset, ptNetPollEnv_cost 1⟩⟩,
    ⟨C₃, fun Cset => ?_⟩⟩
  have hz : (maliciousGMWCircuitFamilyOfDolevStrongExecCutThresholdSource 3 2
      (maliciousGMWCircuitFamilyOfDolevStrongRealNetPort 3)).Tests (sfeFamilyPartyPort 3)
      (maliciousGMWCircuitFamilyOfDolevStrongRealNetPort 3) (dummyAdversary 3 _ _) Cset
      (ptNetPollEnv 3) :=
    ⟨ptNetPollEnv_isPPT 3, DolevStrong.card_le_pred_or_eq_univ Cset, ptNetPollEnv_cost 3⟩
  exact ⟨(hd₃.carry Cset _ hz).2, hd₃.close Cset _ hz⟩

-- 4. Threshold rejection (`(3, 1, {0, 1})` and `(2, 0, {0})`) plus non-steady adversary
-- (`bcStashAdv`) rejected by both threshold source profiles yet accepted by the closed strict-PPT
-- real and ideal execution laws even at above-threshold `{0, 1}` with `(κ, z)`-scaling traffic.
private example :
    let net₃ := maliciousGMWCircuitFamilyOfDolevStrongRealNetPort 3
    let net₂ := maliciousGMWCircuitFamilyOfDolevStrongRealNetPort 2
    let A := bcStashAdv (n := 3) net₃ (ptSlot0Broadcast 3)
    ¬ (maliciousGMWCircuitFamilyOfDolevStrongThresholdSource 3 1 net₃).Tests
        (sfeFamilyPartyPort 3) net₃ (dummyAdversary 3 _ _) {0, 1} (ptNetPollEnv 3) ∧
    ¬ (maliciousGMWCircuitFamilyOfDolevStrongExecCutThresholdSource 3 1 net₃).Tests
        (sfeFamilyPartyPort 3) net₃ (dummyAdversary 3 _ _) {0, 1} (ptNetPollEnv 3) ∧
    ¬ (maliciousGMWCircuitFamilyOfDolevStrongThresholdSource 2 0 net₂).Tests
        (sfeFamilyPartyPort 2) net₂ (dummyAdversary 2 _ _) {0} (ptNetPollEnv 2) ∧
    ¬ SteadyAdversaryAdmissible net₃ bitsPort A ∧
    ¬ (maliciousGMWCircuitFamilyOfDolevStrongThresholdSource 3 1 bitsPort).Eligible bitsPort A ∧
    ¬ (maliciousGMWCircuitFamilyOfDolevStrongExecCutThresholdSource 3 1 bitsPort).Eligible
        bitsPort A ∧
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * ptWidth κ) (3 * ptWidth κ),
      IsPPT encBool (fun κ z => exec (maliciousGMWCircuitFamilyProtocolOfDolevStrong 3 1
        ptWidth ptWidth C) A {0, 1} (ptScaleCtrlEnv 3) κ z) ∧
      IsPPT encBool (fun κ z => exec (fsfePolyTime 3 ptWidth ptWidth ptShift).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfDolevStrong 3 1 ptWidth ptWidth C) A)
        {0, 1} (ptScaleCtrlEnv 3) κ z) := by
  intro net₃ net₂ A
  have hbad₃ : ¬ (({0, 1} : Finset (Fin 3)).card ≤ 1 ∨ ({0, 1} : Finset (Fin 3)) = Finset.univ) :=
    by decide
  have hbad₂ : ¬ (({0} : Finset (Fin 2)).card ≤ 0 ∨ ({0} : Finset (Fin 2)) = Finset.univ) :=
    by decide
  have hinj : Function.Injective (fun k : ℕ =>
      (Sum.inl (some (.output (List.replicate k true))) : PTDSReply 3)) := fun _ _ h => by
    simpa only [List.length_replicate] using congrArg List.length
      (SFEOutput.output.inj (Option.some.inj (Sum.inl.inj h)))
  have hns : ¬ SteadyAdversaryAdmissible net₃ bitsPort A :=
    not_steady_bcStashAdv net₃ (ptSlot0Broadcast 3) hinj
  obtain ⟨C, -, -, -, hctl⟩ :=
    exists_maliciousGMWOfDolevStrong_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le
      3 1 ptWidth_polyTime ptWidth_polyTime ptShift_polyTime
  obtain ⟨-, -, hclosed⟩ := hctl bitsPort
  exact ⟨fun h => hbad₃ h.2, fun h => hbad₃ h.2.1, fun h => hbad₂ h.2, hns,
    fun h => hns h.2, fun h => hns h.2, C, hclosed A (bcStashAdv_isPPT net₃ _)
      (bcStashAdv_cost net₃ _) {0, 1} (ptScaleCtrlEnv 3)
      (ptScaleCtrlEnv_isPPT 3) (ptScaleCtrlEnv_cost 3)⟩

-- 5. `#10521` echo-doubling separation on `fsfePolyTime`: `bcDoublingAdv` and `dsboFeedbackEnv`
-- are admitted by the uncapped threshold profile (yielding a simulator `S` with `Close`), yet
-- rejected by `ExecCutThresholdSource` and lacking `ExecCap` against `fsfePolyTime`.
private example :
    let net := maliciousGMWCircuitFamilyOfDolevStrongRealNetPort 3
    let A := bcDoublingAdv 3 net
    let ideal := (fsfePolyTime 3 ptWidth ptWidth ptShift).toProtocol
    let src := maliciousGMWCircuitFamilyOfDolevStrongThresholdSource 3 1 bitsPort
    let cut := maliciousGMWCircuitFamilyOfDolevStrongExecCutThresholdSource 3 1 bitsPort
    src.Eligible bitsPort A ∧ src.Tests (sfeFamilyPartyPort 3) bitsPort A {1} dsboFeedbackEnv ∧
    ¬ cut.Tests (sfeFamilyPartyPort 3) bitsPort A {1} dsboFeedbackEnv ∧
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * ptWidth κ) (3 * ptWidth κ),
      (∃ S, Computational.Close
        (exec (maliciousGMWCircuitFamilyProtocolOfDolevStrong 3 1 ptWidth ptWidth C) A {1}
          dsboFeedbackEnv)
        (exec ideal S {1} dsboFeedbackEnv)) ∧
      ¬ Computational.ExecCap (sfeFamilyPartyPort 3) (sfeBackPort 3) bitsPort ideal
        (compSim (maliciousGMWCircuitFamilySimOfDolevStrong 3 1 ptWidth ptWidth C) A)
        {1} dsboFeedbackEnv := by
  intro net A ideal src cut
  have hA : src.Eligible bitsPort A := ⟨bcDoublingAdv_isPPT 3 net, bcDoublingAdv_steady 3 net⟩
  have hZ : src.Tests (sfeFamilyPartyPort 3) bitsPort A {1} dsboFeedbackEnv :=
    ⟨dsboFeedbackEnv_isPPT, .inl (by decide)⟩
  have hnoReal : ¬ Computational.AdversaryCap (sfeFamilyPartyPort 3) net bitsPort A {1}
      dsboFeedbackEnv := not_adversaryCap_dsboFeedbackEnv {1} fun _ _ s => ⟨s, rfl⟩
  obtain ⟨C, -, -, -, hctl⟩ :=
    exists_maliciousGMWOfDolevStrong_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le
      3 1 ptWidth_polyTime ptWidth_polyTime ptShift_polyTime
  obtain ⟨S, w⟩ := (hctl bitsPort).1 A hA
  refine ⟨hA, hZ, fun h => hnoReal (hA.1.liftAdversary.replyCapOn_of_cost {1} _ h.2.2),
    C, ⟨S, w.close {1} _ hZ⟩, fun h => not_adversaryCap_dsboFeedbackEnv {1} ?_ h.1⟩
  intro κ u s
  refine ⟨s, ?_⟩
  simp only [compSim, Machine.comp, A, bcDoublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
  rfl

-- 6. Broken-protocol refutation against `fsfePolyTime` (uncapped and `Profile.execCut`).
private def ptPrematureSFE : Protocol 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfDolevStrongRealQ 3) (Unit ⊕ AuthGMWOfDolevStrongRealR 3) := fun _ _ =>
  { State := Unit, init := pure (), handle := fun
      | .inl (_, .query) => pure (some (.output [true]))
      | .inl _ => pure none
      | .inr _ => pure (.inl ()) }

private def ptPollOnceEnv {Q R : Type} :
    Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R := fun _ _ => do
  let o ← ProbOracleComp.query (spec := execSpec 3 _ _ Q R) (.inl ((1 : Fin 3), .query))
  pure o.isSome

private theorem ptPollOnceEnv_isPPT {Q R : Type} (ctl : WordPort Q R) :
    ptPollOnceEnv.IsPPT (sfeFamilyPartyPort 3) ctl := by
  let iE := WordInterface.exec (sfeFamilyPartyPort 3) ctl
  have hq := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfeFamilyPartyPort 3).query (1, .query)))
    (show ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary by fun_prop)
  have _ := (sfeFamilyPartyPort 3).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfeFamilyPartyPort 3).replyDecoder.decode p.2).isSome)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (hq.bind_with
    (second := fun _ u => pure ((sfeFamilyPartyPort 3).replyDecoder.decode u).isSome)
    hfin.isOraclePPTOn).congr fun _ _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        simp only [ptPollOnceEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
          bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
          Sum.map_inl, Sum.elim_inl]
        rfl)

private theorem eval_ptPollOnce_fsfePolyTime {Q R : Type}
    (S : ExecAdversary 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 3) (SFEBackdoorReply 3) Q R) (κ : ℕ) (z : List Bool) :
    (exec (fsfePolyTime 3 ptWidth ptWidth ptShift).toProtocol S {0} ptPollOnceEnv κ z).eval =
      PMF.pure false := by
  let MI := execMachine (fsfePolyTime 3 ptWidth ptWidth ptShift).toProtocol S κ {0}
  let s₀ : SFEFamilyState 3 := { secParam := κ }
  let mk (sA : (S κ {0}).State) : MI.State := (sA, s₀)
  have hinit : MI.init.eval = (S κ {0}).init.eval.map mk := by
    change ((S κ {0}).init >>= fun sA => pure (mk sA)).eval = _
    rw [ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    rfl
  change (MI.run (ptPollOnceEnv κ z)).eval = _
  rw [Machine.eval_run_eq_bind_closeEval, hinit, PMF.bind_map]
  refine (congrArg _ (funext fun sA => ?_)).trans (PMF.bind_const _ _)
  have hs : (MI.handle (.inl (1, .query))).run (mk sA) = pure (none, mk sA) := by
    rw [execMachine_handle_inl_of_notMem _ S κ {0} (by decide) .query (mk sA)]
    change (fun p : Option (SFEOutput (List Bool)) × SFEFamilyState 3 =>
      (p.1, (sA, p.2))) <$> ProbOracleComp.sample (pure (none, s₀)) = _
    rw [ProbOracleComp.sample_pure, map_pure]
    rfl
  dsimp only [Function.comp_apply, ptPollOnceEnv]
  rw [Machine.runFrom_bind, Machine.runFrom_query, hs, pure_bind, Machine.runFrom_pure,
    Machine.closeEval_pure, PMF.pure_map]
  rfl

private example : let net := maliciousGMWCircuitFamilyOfDolevStrongRealNetPort 3
    let ideal := (fsfePolyTime 3 ptWidth ptWidth ptShift).toProtocol
    ¬ Computational.EmulatesOn (sfeFamilyPartyPort 3) net
        (maliciousGMWCircuitFamilyOfDolevStrongThresholdSource 3 1 net)
        (maliciousGMWCircuitFamilyTarget 3 _ _) ptPrematureSFE ideal ∧
    ¬ Computational.EmulatesOn (sfeFamilyPartyPort 3) net
        (maliciousGMWCircuitFamilyOfDolevStrongExecCutThresholdSource 3 1 net)
        (Computational.Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3) net ideal)
        ptPrematureSFE ideal := by
  intro net ideal
  have hD := maliciousGMWCircuitFamilyOfDolevStrongThresholdSource_eligible_dummy 3 1
  have hZ := ptPollOnceEnv_isPPT net
  have hreal (κ : ℕ) (z : List Bool) :
      (exec ptPrematureSFE (dummyAdversary 3 _ _) {0} ptPollOnceEnv κ z).eval = PMF.pure true := by
    let MF := corruptRouter ({0} : Finset (Fin 3)) (ptPrematureSFE κ {0})
    let u₀ : MF.State := ()
    have hs : (MF.handle (.inl (1, .query))).run u₀ = pure (some (.output [true]), u₀) :=
      congrFun (congrArg StateT.run
        (corruptRouter_handle_inl_of_notMem {0} (ptPrematureSFE κ {0}) (by decide) .query)) ()
    rw [exec_dummyAdversary]
    change (MF.run (ptPollOnceEnv κ z)).eval = _
    rw [Machine.eval_run_eq_bind_closeEval,
      show MF.init.eval = PMF.pure u₀ from ProbComp.eval_pure _, PMF.pure_bind]
    dsimp only [ptPollOnceEnv]
    rw [Machine.runFrom_bind, Machine.runFrom_query, hs, pure_bind, Machine.runFrom_pure,
      Machine.closeEval_pure, PMF.pure_map]
    rfl
  have href (S : ExecAdversary 3 _ _ _ _ (PTDSQuery 3) (PTDSReply 3))
      (hc : Computational.Close
        (exec ptPrematureSFE (dummyAdversary 3 _ _) {0} ptPollOnceEnv)
        (exec ideal S {0} ptPollOnceEnv)) : False :=
    not_negligible_const one_ne_zero (negligible_of_le (hc dsboUnaryDraw dsboUnaryDraw_isPPTOn)
      fun κ => by
        simp only [Computational.sampled, dsboUnaryDraw, ProbComp.eval_pure, PMF.pure_bind,
          hreal, ideal, eval_ptPollOnce_fsfePolyTime S]
        simp [Game.advantage, Game.succProbability])
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, w⟩ := h _ hD
    exact href S (w.close {0} _ ⟨hZ, .inl (by decide)⟩)
  · obtain ⟨S, w⟩ := h _ hD
    exact href S (w.close {0} _ ⟨hZ, .inl (by decide),
      ⟨fun _ => ((sfeFamilyPartyPort 3).query (1, .query)).length + 1 + 0, .const _,
        fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩⟩)

end CslibFrontierTests.Crypto.UCPolyTimeSFEDolevStrong

/-!
## Polynomial-time `fsfePolyTime` over threshold Dolev–Strong and bit OT (#1212, #5285, #10521)

Direct tests for
`exists_maliciousGMWOfDolevStrongBitOT_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le`
(`PolyTimeSFEDolevStrongBitOT`), reusing the scaling functions, control-port environments,
single-poll refutation helpers, and polymorphic adversaries from earlier sections of this file.
-/

namespace CslibFrontierTests.Crypto.UCPolyTimeSFEDolevStrongBitOT

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Encoding Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCMultiHComExecCut (bitsPort)
open CslibFrontierTests.Crypto.UCAuthGMWWordOfBCExecCut
  (bcStashAdv bcStashAdv_isPPT bcStashAdv_cost not_steady_bcStashAdv
    bcDoublingAdv bcDoublingAdv_isPPT bcDoublingAdv_steady)
open CslibFrontierTests.Crypto.UCMaliciousGMWWordOfDolevStrongBitOT
  (dsboUnaryDraw dsboUnaryDraw_isPPTOn dsboFeedbackEnv dsboFeedbackEnv_isPPT
    not_adversaryCap_dsboFeedbackEnv)
open CslibFrontierTests.Crypto.UCPolyTimeSFEDolevStrong
  (ptWidth ptWidth_polyTime ptShift ptShift_polyTime ptNotHead ptNotHead_polyTime
    ptSfeInput_polyTime ptScaleCtrlEnv ptScaleCtrlEnv_isPPT ptScaleCtrlEnv_cost
    ptPollOnceEnv ptPollOnceEnv_isPPT eval_ptPollOnce_fsfePolyTime)
open scoped NNReal

private abbrev PTDSBOQuery (n : ℕ) :=
  RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n)

private abbrev PTDSBOReply (n : ℕ) :=
  RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n)

private def ptboOuterDS (n : ℕ) [NeZero n] : PTDSBOQuery n :=
  .inr (.inr (.inr (.sub 0 (.inl (0, (⟨0, 0⟩, .broadcast [true]))))))

private def ptboInnerDS (n : ℕ) [NeZero n] : PTDSBOQuery n :=
  .inr (.inr (.inr (.sub (0 : Fin (pairCount n + 1)).succ
    (.inr (.sub 0 (.inr (.inr (.inr (⟨0, 0⟩, .advanceRound)))))))))

/-- Interactive `(κ, z)`-dependent environment submitting a `(κ + 1)`-bit input, querying both
outer slot `0` and slot `1`'s inner slot `0` Dolev–Strong instances, and polling party `0`. -/
private def ptboNetPollEnv (n : ℕ) [NeZero n] :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (PTDSBOQuery n) (PTDSBOReply n) :=
  fun κ z => do
    let _ ← ProbOracleComp.query (spec := execSpec n _ _ (PTDSBOQuery n) (PTDSBOReply n))
      (.inl (0, .input (List.replicate (κ + 1) (z.headD false))))
    let _ ← ProbOracleComp.query (spec := execSpec n _ _ (PTDSBOQuery n) (PTDSBOReply n))
      (.inr (ptboOuterDS n))
    let _ ← ProbOracleComp.query (spec := execSpec n _ _ (PTDSBOQuery n) (PTDSBOReply n))
      (.inr (ptboInnerDS n))
    let o ← ProbOracleComp.query (spec := execSpec n _ _ (PTDSBOQuery n) (PTDSBOReply n))
      (.inl (0, .query))
    pure o.isSome

private theorem ptboNetPollEnv_isPPT (n : ℕ) [NeZero n] :
    (ptboNetPollEnv n).IsPPT (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n) := by
  let net := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n
  let iE := WordInterface.exec (sfeFamilyPartyPort n) net
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hp : ComputableInPolyTime (fun e : EnvParam => (e.secParam, e.aux))
      encEnvParam (encProd encUnary encBits) :=
    (show ComputableInPolyTime EnvParam.secParam encEnvParam encUnary by fun_prop).prod
      (show ComputableInPolyTime EnvParam.aux encEnvParam encBits by fun_prop)
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    ((ptSfeInput_polyTime n).comp hp) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (net.query (ptboOuterDS n))) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (net.query (ptboInnerDS n))) hlim
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfeFamilyPartyPort n).query (0, .query))) hlim
  have _ := (sfeFamilyPartyPort n).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfeFamilyPartyPort n).replyDecoder.decode p.2).isSome)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.seq (hq₄.bind_with
    (second := fun _ u => pure ((sfeFamilyPartyPort n).replyDecoder.decode u).isSome)
    hfin.isOraclePPTOn)))).congr fun _ _ o t => by
      apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
      simp only [ptboNetPollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
        Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
      rfl

private theorem ptboNetPollEnv_cost (n : ℕ) [NeZero n] :
    HasPolyRequestCost (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n) (ptboNetPollEnv n) := by
  let net := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n
  have _ := ptSfeInput_polyTime n
  exact ⟨fun p =>
      ((sfeFamilyPartyPort n).query
        (0, .input (List.replicate (p.1 + 1) (p.2.headD false)))).length + 1 +
      ((net.query (ptboOuterDS n)).length + 1 +
      ((net.query (ptboInnerDS n)).length + 1 +
      (((sfeFamilyPartyPort n).query (0, .query)).length + 1 + 0))),
    by realize_ppt, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

private theorem ptboNetPollEnv_queryBounded (n : ℕ) [NeZero n] (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (ptboNetPollEnv n κ z) 4 :=
  (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0

-- 1. Positive 3-party scaling-width (`wIn = wOut = κ + 1`) threshold instantiation at `(3, 1)`:
-- exercises compiled circuit uniformity, real `IsPPT`, negligible error on the growing schedule
-- `κ + 4`, both `EmulatesOn` conclusions and `ConcreteEmulates` over an arbitrary control port,
-- concrete call-indexed bounds at downward-closed `{0}` (`q = 0`) and non-downward-closed `{1}`
-- (`q = 4`), uncapped `ThresholdSource` admission at `{1}`, and the dummy-adversary
-- `Profile.execCut` witness plus closed real/ideal `IsPPT` laws across `∅`, `{1}`, and `univ`.
private example {Q R : Type} (ctl : WordPort Q R) (κ : ℕ) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * ptWidth κ) (3 * ptWidth κ),
      let π := maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT 3 1 ptWidth ptWidth C
      let D := maliciousGMWCircuitFamilySimOfDolevStrongBitOT 3 1 ptWidth ptWidth C
      let ideal := (fsfePolyTime 3 ptWidth ptWidth ptShift).toProtocol
      let net := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 3
      let err := maliciousGMWCircuitFamilyOfDolevStrongBitOTErr 3 ptWidth ptWidth C
      ComputableInPolyTime (fun k => (C k).code) encUnary Boolean.encCode ∧
      π.IsPPT (sfeFamilyPartyPort 3)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (authGMWOfDolevStrongBitOTRealNetPort 3)) ∧
      Negligible (fun k => err k (k + 4)) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 3) ctl
        (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource 3 1 ctl)
        (maliciousGMWCircuitFamilyTarget 3 Q R) π ideal ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 3) ctl
        (maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource 3 1 ctl)
        (Computational.Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3) ctl ideal)
        π ideal ∧
      Computational.ConcreteEmulates
        (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource 3 1 ctl)
        (maliciousGMWCircuitFamilyCallTarget 3 ctl) π ideal (fun _ q => q) err ∧
      (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource 3 1 net).Tests
        (sfeFamilyPartyPort 3) net (dummyAdversary 3 _ _) {1} (ptboNetPollEnv 3) ∧
      Game.advantage
          (Computational.sampled (exec π (dummyAdversary 3 _ _) {0} (ptboNetPollEnv 3))
            dsboUnaryDraw κ)
          (Computational.sampled
            (exec ideal (compSim D (dummyAdversary 3 _ _)) {0} (ptboNetPollEnv 3))
            dsboUnaryDraw κ) ≤ err κ 0 ∧
      Game.advantage
          (Computational.sampled (exec π (dummyAdversary 3 _ _) {1} (ptboNetPollEnv 3))
            dsboUnaryDraw κ)
          (Computational.sampled
            (exec ideal (compSim D (dummyAdversary 3 _ _)) {1} (ptboNetPollEnv 3))
            dsboUnaryDraw κ) ≤ err κ 4 ∧
      ∀ Cset : Finset (Fin 3), Cset = ∅ ∨ Cset = {1} ∨ Cset = Finset.univ →
        Computational.ExecCap (sfeFamilyPartyPort 3) (sfeBackPort 3) net ideal D Cset
          (ptboNetPollEnv 3) ∧
        Computational.Close (exec π (dummyAdversary 3 _ _) Cset (ptboNetPollEnv 3))
          (exec ideal D Cset (ptboNetPollEnv 3)) ∧
        IsPPT encBool (fun k w => exec ideal D Cset (ptboNetPollEnv 3) k w) ∧
        IsPPT encBool (fun k w => exec π (dummyAdversary 3 _ _) Cset (ptboNetPollEnv 3) k w) ∧
        IsPPT encBool (fun k w =>
          exec ideal (compSim D (dummyAdversary 3 _ _)) Cset (ptboNetPollEnv 3) k w) := by
  obtain ⟨C, hcode, hπ, herr, hdummy, hctl⟩ :=
    exists_maliciousGMWOfDolevStrongBitOT_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le
      3 1 ptWidth_polyTime ptWidth_polyTime ptShift_polyTime
  let net := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 3
  have hd := maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource_eligible_dummy 3 1
  have hF := fsfePolyTime_isPPT 3 (ComputableInPolyTime.unary_to_binary.comp ptWidth_polyTime)
    ptWidth_polyTime ptShift_polyTime
  obtain ⟨huncap, hexec, hconc, -⟩ := hctl ctl
  obtain ⟨-, -, hconcNet, hclosed⟩ := hctl net
  have hw := hconcNet _ hd
  have hq4 (k : ℕ) (w : List Bool) :
      ProbOracleComp.IsQueryBounded
        (absorbAdversary ({1} : Finset (Fin 3)) (dummyAdversary 3 _ _)
          (ptboNetPollEnv 3) k w) 4 := by
    rw [absorbAdversary_dummy]
    exact ptboNetPollEnv_queryBounded 3 k w
  have hdown0 : ∀ i j : Fin 3, i < j → j ∈ ({0} : Finset (Fin 3)) →
      i ∈ ({0} : Finset (Fin 3)) := by decide
  refine ⟨C, hcode, hπ, herr _ (by fun_prop), huncap, hexec, fun A hA => ⟨_, hconc A hA⟩,
    ⟨ptboNetPollEnv_isPPT 3, .inl (by decide), .inr ⟨Polynomial.C 4, fun k w => by
      simpa only [Polynomial.eval_C] using hq4 k w⟩⟩,
    hw.bound κ 0 {0} (ptboNetPollEnv 3) dsboUnaryDraw ⟨.inl (by decide), .inl hdown0⟩,
    hw.bound κ 4 {1} (ptboNetPollEnv 3) dsboUnaryDraw ⟨.inl (by decide), .inr fun w _ => hq4 κ w⟩,
    fun Cset hC => ?_⟩
  have hthresh : Cset.card ≤ 1 ∨ Cset = Finset.univ := by
    rcases hC with rfl | rfl | rfl
    · exact .inl (by decide)
    · exact .inl (by decide)
    · exact .inr rfl
  have hz : (maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource 3 1 net).Tests
      (sfeFamilyPartyPort 3) net (dummyAdversary 3 _ _) Cset (ptboNetPollEnv 3) :=
    ⟨ptboNetPollEnv_isPPT 3, ptboNetPollEnv_cost 3, hthresh⟩
  exact ⟨(hdummy.carry Cset _ hz).2, hdummy.close Cset _ hz,
    hdummy.isPPT_ideal_exec rfl (fun h => h.2)
      (WordPort.computable_partyIndex sfeFamilyInputPort) hF.toProtocol hz,
    hclosed _ hd.1 hd.2.requestCostBounded Cset _ (ptboNetPollEnv_isPPT 3) (ptboNetPollEnv_cost 3)⟩

-- 2. Boundary checks and dual-slot expansion: `n = 1, t = 0` with asymmetric widths `(κ + 1 → 1)`
-- on `ptNotHead`, and full-coverage `t = n - 1` at `(3, 2)` on `ptShift` (covering every
-- `Cset : Finset (Fin 3)`, concrete `q = 4` bound at dishonest-majority non-downward-closed
-- `{1, 2}`, and exact dual-slot expansion into two local `DolevStrong.fMultiSyncSigWord` instances
-- plus `multiHComPairSubsOfBitOT` and `hComMulWordProtocolOfBitOT` on the same compiled `C`).
private example (κ : ℕ) (z : List Bool) :
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (1 * ptWidth κ) (1 * 1),
      let π := maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT 1 0 ptWidth (fun _ => 1) C
      let D := maliciousGMWCircuitFamilySimOfDolevStrongBitOT 1 0 ptWidth (fun _ => 1) C
      let ideal := (fsfePolyTime 1 ptWidth (fun _ => 1) ptNotHead).toProtocol
      ∀ Cset : Finset (Fin 1),
        Computational.Close (exec π (dummyAdversary 1 _ _) Cset (ptboNetPollEnv 1))
          (exec ideal D Cset (ptboNetPollEnv 1))) ∧
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * ptWidth κ) (3 * ptWidth κ),
      let π := maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT 3 2 ptWidth ptWidth C
      let D := maliciousGMWCircuitFamilySimOfDolevStrongBitOT 3 2 ptWidth ptWidth C
      let ideal := (fsfePolyTime 3 ptWidth ptWidth ptShift).toProtocol
      let cap := gmwCircuitFamilyCap 3 ptWidth ptWidth C
      (∀ Cset : Finset (Fin 3),
        Computational.ExecCap (sfeFamilyPartyPort 3) (sfeBackPort 3)
          (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 3) ideal D Cset
          (ptboNetPollEnv 3) ∧
        Computational.Close (exec π (dummyAdversary 3 _ _) Cset (ptboNetPollEnv 3))
          (exec ideal D Cset (ptboNetPollEnv 3))) ∧
      Game.advantage
          (Computational.sampled (exec π (dummyAdversary 3 _ _) {1, 2} (ptboNetPollEnv 3))
            dsboUnaryDraw κ)
          (Computational.sampled
            (exec ideal (compSim D (dummyAdversary 3 _ _)) {1, 2} (ptboNetPollEnv 3))
            dsboUnaryDraw κ) ≤
        maliciousGMWCircuitFamilyOfDolevStrongBitOTErr 3 ptWidth ptWidth C κ 4 ∧
      (exec π (dummyAdversary 3 _ _) {1, 2} (ptboNetPollEnv 3) κ z).eval =
        (exec (compose (maliciousGMWCircuitFamilyHybrid 3 ptWidth ptWidth C)
          (composeHetFamily (authGMWHybridWordOfBC 3 cap)
            (singleSlotProto (SubIn := AuthGMWBCSubIn 3) (SubOut := AuthGMWBCSubOut 3)
              (compose (DolevStrong.multiDSHybrid 3 2 (authGMWBCCap 3 cap) multiBCBitMsgCap)
                (DolevStrong.fMultiSyncSigWord 3 3 (authGMWBCCap 3 cap)
                  multiBCBitMsgCap).toProtocol)
              (singleSlotProto (SubIn := AuthGMWSubIn 3) (SubOut := AuthGMWSubOut 3)
                (composeHetFamily (multiHComHybridWordOfBC 3 (authGMWMultiCap 3 cap))
                  (singleSlotProto (SubIn := MultiHComBCSubIn 3) (SubOut := MultiHComBCSubOut 3)
                    (compose (DolevStrong.multiDSHybrid 3 2
                        (multiHComBCCap 3 (authGMWMultiCap 3 cap)) multiHComBCMsgCap)
                      (DolevStrong.fMultiSyncSigWord 3 3
                        (multiHComBCCap 3 (authGMWMultiCap 3 cap)) multiHComBCMsgCap).toProtocol)
                    (multiHComPairSubsOfBitOT 3 (authGMWMultiCap 3 cap))))
                fun e => (hComMulWordProtocolOfBitOT (authGMWPairCap cap)).embedPair
                  (pair0 e) (pair1 e) (pair0_ne_pair1 e)))))
          (dummyAdversary 3 _ _) {1, 2} (ptboNetPollEnv 3) κ z).eval) := by
  obtain ⟨C₁, -, -, -, hd₁, -⟩ :=
    exists_maliciousGMWOfDolevStrongBitOT_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le
      1 0 ptWidth_polyTime (.const 1) ptNotHead_polyTime
  obtain ⟨C₃, -, -, -, hd₃, hctl₃⟩ :=
    exists_maliciousGMWOfDolevStrongBitOT_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le
      3 2 ptWidth_polyTime ptWidth_polyTime ptShift_polyTime
  let net₃ := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 3
  obtain ⟨-, -, hconc₃, -⟩ := hctl₃ net₃
  have hw₃ := hconc₃ _
    (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource_eligible_dummy 3 2)
  refine ⟨⟨C₁, fun Cset => hd₁.close Cset _
      ⟨ptboNetPollEnv_isPPT 1, ptboNetPollEnv_cost 1, DolevStrong.card_le_pred_or_eq_univ Cset⟩⟩,
    ⟨C₃, fun Cset => ?_,
      hw₃.bound κ 4 {1, 2} (ptboNetPollEnv 3) dsboUnaryDraw
        ⟨.inl (by decide), .inr fun w _ => by
          rw [absorbAdversary_dummy]
          exact ptboNetPollEnv_queryBounded 3 κ w⟩,
      eval_exec_maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT_eq_compose
        3 2 ptWidth ptWidth C₃ (dummyAdversary 3 _ _) {1, 2} (ptboNetPollEnv 3) κ z⟩⟩
  have hz : (maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource 3 2 net₃).Tests
      (sfeFamilyPartyPort 3) net₃ (dummyAdversary 3 _ _) Cset (ptboNetPollEnv 3) :=
    ⟨ptboNetPollEnv_isPPT 3, ptboNetPollEnv_cost 3, DolevStrong.card_le_pred_or_eq_univ Cset⟩
  exact ⟨(hd₃.carry Cset _ hz).2, hd₃.close Cset _ hz⟩

-- 3. Threshold rejection (`(3, 1, {0, 1})` and `(2, 0, {0})`), zero-call-budget rejection at
-- non-downward-closed `{1}`, and non-steady adversary (`bcStashAdv`) rejected by all three source
-- profiles yet accepted by both closed strict-PPT output laws at above-threshold `{0, 1}` with
-- `(κ, z)`-scaling control traffic.
private example :
    let net₃ := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 3
    let net₂ := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 2
    let A := bcStashAdv (n := 3) net₃ (ptboOuterDS 3)
    ¬ (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource 3 1 net₃).Tests
        (sfeFamilyPartyPort 3) net₃ (dummyAdversary 3 _ _) {0, 1} (ptboNetPollEnv 3) ∧
    ¬ (maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource 3 1 net₃).Tests
        (sfeFamilyPartyPort 3) net₃ (dummyAdversary 3 _ _) {0, 1} (ptboNetPollEnv 3) ∧
    ¬ (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource 3 1 net₃).tester 0 4
        (dummyAdversary 3 _ _) {0, 1} (ptboNetPollEnv 3) dsboUnaryDraw ∧
    ¬ (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource 3 1 net₃).tester 0 0
        (dummyAdversary 3 _ _) {1} (ptboNetPollEnv 3) dsboUnaryDraw ∧
    ¬ (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource 2 0 net₂).Tests
        (sfeFamilyPartyPort 2) net₂ (dummyAdversary 2 _ _) {0} (ptboNetPollEnv 2) ∧
    ¬ SteadyAdversaryAdmissible net₃ bitsPort A ∧
    ¬ (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource 3 1 bitsPort).Eligible
        bitsPort A ∧
    ¬ (maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource 3 1 bitsPort).Eligible
        bitsPort A ∧
    ¬ (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource 3 1 bitsPort).adversary A ∧
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * ptWidth κ) (3 * ptWidth κ),
      IsPPT encBool (fun κ z => exec (maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT 3 1
        ptWidth ptWidth C) A {0, 1} (ptScaleCtrlEnv 3) κ z) ∧
      IsPPT encBool (fun κ z => exec (fsfePolyTime 3 ptWidth ptWidth ptShift).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT 3 1 ptWidth ptWidth C) A)
        {0, 1} (ptScaleCtrlEnv 3) κ z) := by
  intro net₃ net₂ A
  have hbad₃ : ¬ (({0, 1} : Finset (Fin 3)).card ≤ 1 ∨ ({0, 1} : Finset (Fin 3)) = Finset.univ) :=
    by decide
  have hbad₂ : ¬ (({0} : Finset (Fin 2)).card ≤ 0 ∨ ({0} : Finset (Fin 2)) = Finset.univ) :=
    by decide
  have hnot0 : ¬ (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource 3 1 net₃).tester
      0 0 (dummyAdversary 3 _ _) {1} (ptboNetPollEnv 3) dsboUnaryDraw := by
    rintro ⟨-, hdown | hq⟩
    · exact absurd (hdown 0 1 (by decide) (by decide)) (by decide)
    · have hq0 := hq (encUnary 0) (by simp [dsboUnaryDraw])
      rw [absorbAdversary_dummy] at hq0
      exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp hq0).1 (by simp)
  have hinj : Function.Injective (fun k : ℕ =>
      (Sum.inl (some (.output (List.replicate k true))) : PTDSBOReply 3)) := fun _ _ h => by
    simpa only [List.length_replicate] using congrArg List.length
      (SFEOutput.output.inj (Option.some.inj (Sum.inl.inj h)))
  have hns : ¬ SteadyAdversaryAdmissible net₃ bitsPort A :=
    not_steady_bcStashAdv net₃ (ptboOuterDS 3) hinj
  obtain ⟨C, -, -, -, -, hctl⟩ :=
    exists_maliciousGMWOfDolevStrongBitOT_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le
      3 1 ptWidth_polyTime ptWidth_polyTime ptShift_polyTime
  obtain ⟨-, -, -, hclosed⟩ := hctl bitsPort
  exact ⟨fun h => hbad₃ h.2.1, fun h => hbad₃ h.2.2, fun h => hbad₃ h.1, hnot0,
    fun h => hbad₂ h.2.1, hns, fun h => hns h.2, fun h => hns h.2, fun h => hns h.2, C,
    hclosed A (bcStashAdv_isPPT net₃ _) (bcStashAdv_cost net₃ _) {0, 1} (ptScaleCtrlEnv 3)
      (ptScaleCtrlEnv_isPPT 3) (ptScaleCtrlEnv_cost 3)⟩

-- 4. `#10521` echo-doubling separation on `fsfePolyTime`: `bcDoublingAdv` and `dsboFeedbackEnv`
-- are admitted by the uncapped and `q = 0` call-indexed threshold profiles (yielding `Close` at
-- downward-closed `{0}`), yet rejected by `ExecCutThresholdSource` and by `Profile.execCut` of
-- `fsfePolyTime` (no `ExecCap` and no `Witness` from `src₀` to `execCut`).
private example :
    let net := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 3
    let A := bcDoublingAdv 3 net
    let ideal := (fsfePolyTime 3 ptWidth ptWidth ptShift).toProtocol
    let src₀ := maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource 3 1 bitsPort
    let cut := maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource 3 1 bitsPort
    let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3) bitsPort ideal
    src₀.Eligible bitsPort A ∧ src₀.Tests (sfeFamilyPartyPort 3) bitsPort A {0} dsboFeedbackEnv ∧
    (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource 3 1 bitsPort).tester 0 0
      A {0} dsboFeedbackEnv dsboUnaryDraw ∧
    ¬ cut.Tests (sfeFamilyPartyPort 3) bitsPort A {0} dsboFeedbackEnv ∧
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * ptWidth κ) (3 * ptWidth κ),
      let π := maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT 3 1 ptWidth ptWidth C
      let S₀ := compSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT 3 1 ptWidth ptWidth C) A
      (∃ S, Computational.Close (exec π A {0} dsboFeedbackEnv)
        (exec ideal S {0} dsboFeedbackEnv)) ∧
      ¬ Computational.ExecCap (sfeFamilyPartyPort 3) (sfeBackPort 3) bitsPort ideal
        S₀ {0} dsboFeedbackEnv ∧
      ¬ tgt.Tests (sfeFamilyPartyPort 3) bitsPort S₀ {0} dsboFeedbackEnv ∧
      ¬ Nonempty (Computational.Witness (sfeFamilyPartyPort 3) bitsPort src₀ tgt π ideal A S₀) := by
  intro net A ideal src₀ cut tgt
  have hA : src₀.Eligible bitsPort A := ⟨bcDoublingAdv_isPPT 3 net, bcDoublingAdv_steady 3 net⟩
  have hdown : ∀ i j : Fin 3, i < j → j ∈ ({0} : Finset (Fin 3)) →
      i ∈ ({0} : Finset (Fin 3)) := by decide
  have hZ : src₀.Tests (sfeFamilyPartyPort 3) bitsPort A {0} dsboFeedbackEnv :=
    ⟨dsboFeedbackEnv_isPPT, .inl (by decide), .inl hdown⟩
  have hnoReal : ¬ Computational.AdversaryCap (sfeFamilyPartyPort 3) net bitsPort A {0}
      dsboFeedbackEnv := not_adversaryCap_dsboFeedbackEnv {0} fun _ _ s => ⟨s, rfl⟩
  obtain ⟨C, -, -, -, -, hctl⟩ :=
    exists_maliciousGMWOfDolevStrongBitOT_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le
      3 1 ptWidth_polyTime ptWidth_polyTime ptShift_polyTime
  obtain ⟨S, w⟩ := (hctl bitsPort).1 A hA
  have hnoIdeal : ¬ Computational.ExecCap (sfeFamilyPartyPort 3) (sfeBackPort 3) bitsPort ideal
      (compSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT 3 1 ptWidth ptWidth C) A)
      {0} dsboFeedbackEnv := fun h => not_adversaryCap_dsboFeedbackEnv {0} (fun _ _ s => ⟨s, by
        simp only [compSim, Machine.comp, A, bcDoublingAdv, StateT.run, Machine.runFrom_pure,
          map_pure]
        rfl⟩) h.1
  exact ⟨hA, hZ, ⟨.inl (by decide), .inl hdown⟩,
    fun h => hnoReal (hA.1.liftAdversary.replyCapOn_of_cost {0} _ h.2.1),
    C, ⟨S, w.close {0} _ hZ⟩, hnoIdeal, fun h => hnoIdeal h.2,
    fun ⟨w'⟩ => hnoIdeal (w'.carry {0} _ hZ).2⟩

-- 5. Broken-protocol refutation against `fsfePolyTime` (uncapped `EmulatesOn`, `Profile.execCut`
-- `EmulatesOn`, and `ConcreteEmulates` for every error surface negligible at `q = 0`).
private def ptboPrematureSFE : Protocol 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ 3) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR 3) :=
  fun _ _ =>
    { State := Unit, init := pure (), handle := fun
        | .inl (_, .query) => pure (some (.output [true]))
        | .inl _ => pure none
        | .inr _ => pure (.inl ()) }

private example :
    let net := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 3
    let ideal := (fsfePolyTime 3 ptWidth ptWidth ptShift).toProtocol
    ¬ Computational.EmulatesOn (sfeFamilyPartyPort 3) net
        (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource 3 1 net)
        (maliciousGMWCircuitFamilyTarget 3 _ _) ptboPrematureSFE ideal ∧
    ¬ Computational.EmulatesOn (sfeFamilyPartyPort 3) net
        (maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource 3 1 net)
        (Computational.Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3) net ideal)
        ptboPrematureSFE ideal ∧
    ∀ ε : ℕ → ℕ → ℝ≥0, Negligible (fun κ => ε κ 0) →
      ¬ Computational.ConcreteEmulates
        (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource 3 1 net)
        (maliciousGMWCircuitFamilyCallTarget 3 net) ptboPrematureSFE ideal (fun _ q => q) ε := by
  intro net ideal
  have hD := maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource_eligible_dummy 3 1
  have hZ := ptPollOnceEnv_isPPT net
  have hdown : ∀ i j : Fin 3, i < j → j ∈ ({0} : Finset (Fin 3)) →
      i ∈ ({0} : Finset (Fin 3)) := by decide
  have hreal (κ : ℕ) (z : List Bool) :
      (exec ptboPrematureSFE (dummyAdversary 3 _ _) {0} ptPollOnceEnv κ z).eval =
        PMF.pure true := by
    let MF := corruptRouter ({0} : Finset (Fin 3)) (ptboPrematureSFE κ {0})
    let u₀ : MF.State := ()
    have hs : (MF.handle (.inl (1, .query))).run u₀ = pure (some (.output [true]), u₀) :=
      congrFun (congrArg StateT.run
        (corruptRouter_handle_inl_of_notMem {0} (ptboPrematureSFE κ {0}) (by decide) .query)) ()
    rw [exec_dummyAdversary]
    change (MF.run (ptPollOnceEnv κ z)).eval = _
    rw [Machine.eval_run_eq_bind_closeEval,
      show MF.init.eval = PMF.pure u₀ from ProbComp.eval_pure _, PMF.pure_bind]
    dsimp only [ptPollOnceEnv]
    rw [Machine.runFrom_bind, Machine.runFrom_query, hs, pure_bind, Machine.runFrom_pure,
      Machine.closeEval_pure, PMF.pure_map]
    rfl
  have hadv (S : ExecAdversary 3 _ _ _ _ (PTDSBOQuery 3) (PTDSBOReply 3)) (κ : ℕ) :
      Game.advantage
        (Computational.sampled (exec ptboPrematureSFE (dummyAdversary 3 _ _) {0} ptPollOnceEnv)
          dsboUnaryDraw κ)
        (Computational.sampled (exec ideal S {0} ptPollOnceEnv) dsboUnaryDraw κ) = 1 := by
    simp only [Computational.sampled, dsboUnaryDraw, ProbComp.eval_pure, PMF.pure_bind,
      hreal, ideal, eval_ptPollOnce_fsfePolyTime S]
    simp [Game.advantage, Game.succProbability]
  refine ⟨fun h => ?_, fun h => ?_, fun ε hε h => ?_⟩
  · obtain ⟨S, w⟩ := h _ hD
    exact not_negligible_const one_ne_zero (negligible_of_le
      (w.close {0} _ ⟨hZ, .inl (by decide), .inl hdown⟩ dsboUnaryDraw dsboUnaryDraw_isPPTOn)
      fun κ => (hadv S κ).ge)
  · obtain ⟨S, w⟩ := h _ hD
    exact not_negligible_const one_ne_zero (negligible_of_le
      (w.close {0} _ ⟨hZ, ⟨fun _ => ((sfeFamilyPartyPort 3).query (1, .query)).length + 1 + 0,
        .const _, fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩,
        .inl (by decide)⟩ dsboUnaryDraw dsboUnaryDraw_isPPTOn) fun κ => (hadv S κ).ge)
  · obtain ⟨S, w⟩ := h _ hD
    exact not_negligible_const one_ne_zero (negligible_of_le hε fun κ =>
      (hadv S κ).symm.le.trans (w.bound κ 0 {0} ptPollOnceEnv dsboUnaryDraw
        ⟨.inl (by decide), .inl hdown⟩))

end CslibFrontierTests.Crypto.UCPolyTimeSFEDolevStrongBitOT
