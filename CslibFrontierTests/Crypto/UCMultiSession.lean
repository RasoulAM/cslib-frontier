/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBitOTExecCut
import CslibFrontier.Crypto.Protocols.UC.MultiSession
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Multi-session UC composition tests

* `CslibFrontierTests.Crypto.UCMultiSession`: two-session composition of a faulty relay.
* `CslibFrontierTests.Crypto.UCMultiHComExecCut`: execution-capped emulation of the `n`-party
  homomorphic commitment `fMultiHComWord` over pairwise `fHCom2Word` sessions (#1212, #10521).
* `CslibFrontierTests.Crypto.UCMultiHComWordOfBitOTExecCut`: execution-capped emulation of
  `fMultiHComWord` directly over pairwise 1-out-of-2 bit OT (`fot Bool`) (#1212, #10521).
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
