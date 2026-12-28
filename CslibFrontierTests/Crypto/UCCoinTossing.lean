/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Composition
import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing
import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Certificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.ExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWWordOfDolevStrong
import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossing
import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossingConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.NormNum

/-!
# UC coin tossing and PPT tests
-/

set_option linter.privateModule false

/-!
## Module-mode client tests for UC Coin Tossing

Exercises `unifBool`, `fcoin`, `coinTossHybrid`, `coinTossProtocol`, `coinTossSim`, behavioral
scenarios (honest uniformity/agreement, selective delivery and explicit abort by corrupted
committer `0`, non-abortability and forged-bit rejection, `C = {1}` unbiasedness), all realization
theorems, and `compose_trans` via public exports and the shared port/kernel evaluation laws.
-/
namespace CslibFrontierTests.Crypto.UCCoinTossing

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

private abbrev CTEnv := Environment 2 CoinTossInput CoinTossOutput
  (RoutedNetQ 2 CoinTossInput CoinTossFullNetQ) (RoutedNetR CoinTossOutput CoinTossFullNetR)
private abbrev qA := queryAdv (n := 2) (In := CoinTossInput) (Out := CoinTossOutput)
  (AdvQ := RoutedNetQ 2 CoinTossInput CoinTossFullNetQ)
  (AdvR := RoutedNetR CoinTossOutput CoinTossFullNetR)
private abbrev qFcom (bq : CommitmentBackdoor) := qA (.inr (.inr (.inr bq)))
private abbrev qNet (nq : CoinTossNetQ) := qA (.inr (.inl nq))
private abbrev qCom (i : Fin 2) (x : CommitmentInput) := qA (.inr (.inr (.inl (i, x))))

private theorem eval_bind_bool (f : Bool → Bool) :
    (unifBool.eval.bind fun c => PMF.pure (f c)) true =
      (if f false then (2 : ℝ≥0∞)⁻¹ else 0) + (if f true then (2 : ℝ≥0∞)⁻¹ else 0) := by
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [PMF.pure_apply, eq_comm (a := true), add_comm]

local macro "run_ideal_step" : tactic =>
  `(tactic| simp only [qFcom, qNet, qCom, qA, queryParty, queryAdv,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      coinTossIdealStep_inl, coinTossIdealStep_inr_inr,
      runFcoin_pure, runFcoin_bind, runFcoin_sample, runFcoin_q_inl, runFcoin_q_inr,
      pollFcoin, coinTossSim, simEnsureReceiverBit, simFinishOpen, syncHonestCommitter,
      ValComState.applyDeliverCommit, ValComState.applyDeliverOpen, ValComState.applyOpen,
      ValComState.receiverView, ValComState.backdoorView,
      fcoin, StateT.run, ValComState.committed, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.map, PMF.pure_bind, PMF.bind_bind, PMF.bind_const,
      PMF.pure_apply_self, Finset.notMem_empty, Finset.mem_singleton, not_false_eq_true,
      ↓reduceIte, decide_true, decide_false, Bool.false_eq_true, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false,
      Bool.true_or, Bool.false_or, Bool.false_xor, Bool.true_xor, Bool.xor_false, Bool.xor_true,
      Bool.not_not, Option.bind_some, Option.getD_some, Option.map_some, Option.isNone_none,
      Option.isNone_some, Option.isSome_some, Option.isSome_none, reduceCtorEq, Fin.isValue,
      show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide, eq_self, ne_eq,
      beq_self_eq_true, bne_self_eq_false, and_self, true_and, and_true, false_and, and_false,
      or_self, true_or, or_true, false_or, or_false, not_true_eq_false, Function.comp_def])

local macro "run_ideal" e:ident : tactic =>
  `(tactic| (rw [eval_exec_fcoin_coinTossSim]; simp only [$e:ident]; run_ideal_step))

-- 1. `unifBool` & `fcoin` non-vacuity, hiding, and budget witnesses.
example : unifBool.IsQueryBounded 1 ∧ unifBool.eval true = (2 : ℝ≥0∞)⁻¹ ∧
    unifBool.eval false = (2 : ℝ≥0∞)⁻¹ ∧ fcoin.toProtocol.PolyBounded 1 ∧
    coinTossHybrid.PolyBounded 3 ∧ coinTossProtocol.PolyBounded 4 ∧
    coinTossSim.PolyBounded 4 ∧
    ∀ κ C, (corruptRouter C (fcoin.toProtocol κ C)).IsBounded 1 :=
  ⟨unifBool_isQueryBounded, eval_unifBool_apply true, eval_unifBool_apply false,
    fcoin_polyBounded, coinTossHybrid_polyBounded, coinTossProtocol_polyBounded,
    coinTossSim_polyBounded, corruptRouter_fcoin_isBounded⟩

private def fcoinStatus (C : Finset (Fin 2)) : ProbComp (Option CoinTossStatus) := do
  let s0 ← fcoin.init 0 C
  let (_, s1) ← (fcoin.onInput 0 .toss).run s0
  let (_, s2) ← (fcoin.onInput 1 .toss).run s1
  return (← (fcoin.onBackdoor .query).run s2).1

example : (fcoinStatus {1}).eval (some ⟨true, true, none⟩) = 1 ∧
    (fcoinStatus ∅).eval (some ⟨true, true, none⟩) = 1 ∧
    ((fcoinStatus {0}).eval.map fun o => (o.bind CoinTossStatus.coin).isSome) true = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [fcoinStatus, fcoin, StateT.run, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      PMF.pure_bind, PMF.bind_bind, PMF.bind_const, PMF.pure_apply_self, Finset.notMem_empty,
      Finset.mem_singleton, show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide,
      decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, Bool.true_and, Bool.false_and,
      Bool.true_or, Bool.false_or, Option.isNone_none, Option.bind_some, Option.isSome_some,
      Function.comp_def]

-- 2. Honest completeness, uniformity, and agreement (`C = ∅`).
private def honestTossEnv (p : Option CoinTossOutput → Option CoinTossOutput → Bool) : CTEnv :=
  fun _ _ => do
    let _ ← queryParty 0 .toss; let _ ← queryParty 1 .toss; let _ ← qFcom .deliverCommit
    let b := match ← qNet .readBit with | .inr (.inl (.bitMsg (some b))) => b | _ => false
    let _ ← qNet (.deliverBit b); let _ ← qFcom .deliverOpen
    return p (← queryParty 0 .query) (← queryParty 1 .query)

example (κ : ℕ) (z : List Bool) :
    (∀ b : Bool, (exec coinTossProtocol (dummyAdversary 2 _ _) ∅
      (honestTossEnv fun o0 _ => decide (o0 = some (.coin b))) κ z).eval true = (2 : ℝ≥0∞)⁻¹) ∧
    (exec coinTossProtocol (dummyAdversary 2 _ _) ∅ (honestTossEnv fun o0 o1 =>
      decide (o0 = o1 ∧ o0 ≠ none ∧ o0 ≠ some .abort)) κ z).eval true = 1 :=
  ⟨fun b => by rw [eval_exec_coinToss_eq]; run_ideal honestTossEnv
               rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.bind_apply, PMF.bind_apply,
                 tsum_fintype, tsum_fintype, Fintype.sum_bool, Fintype.sum_bool]
               cases b <;> simp [PMF.pure_apply, ENNReal.inv_two_add_inv_two],
   by rw [eval_exec_coinToss_eq]; run_ideal honestTossEnv
      rw [eval_bind_bool]; simp [ENNReal.inv_two_add_inv_two]⟩

-- 3. Selective delivery/abort (`C = {0}`), non-abortability & forged bit (`C = ∅`),
-- unbiasedness (`C = {1}`).
private def selectiveAbortEnv (target : Option CoinTossOutput) : CTEnv := fun _ _ => do
  let _ ← queryParty 1 .toss; let _ ← qCom 0 (.commit false); let _ ← qFcom .deliverCommit
  let b1 := match ← qNet .readBit with | .inr (.inl (.bitMsg (some b))) => b | _ => false
  if b1 then let _ ← qCom 0 .openCom; let _ ← qFcom .deliverOpen else let _ ← qNet .abort1
  return decide ((← queryParty 1 .query) = target)

private def forgedAbortEnv : CTEnv := fun _ _ => do
  let _ ← queryParty 0 .toss; let _ ← queryParty 1 .toss
  let _ ← qNet .abort0; let _ ← qNet .abort1
  let _ ← qNet (.deliverBit false); let _ ← qNet (.deliverBit true)
  return decide ((← queryParty 0 .query) = none ∧ (← queryParty 1 .query) = none)

private def wrongBitAuthEnv : CTEnv := fun _ _ => do
  let _ ← queryParty 0 .toss; let _ ← queryParty 1 .toss; let _ ← qFcom .deliverCommit
  let b := match ← qNet .readBit with | .inr (.inl (.bitMsg (some b))) => b | _ => false
  let _ ← qNet (.deliverBit (!b))
  let mid0 ← queryParty 0 .query
  let _ ← qNet (.deliverBit b); let _ ← qFcom .deliverOpen
  let o0 ← queryParty 0 .query; let o1 ← queryParty 1 .query
  return decide (mid0 = none ∧ o0 = o1 ∧ o0 ≠ none ∧ o0 ≠ some .abort)

private def corruptRecvEnv (b1 target : Bool) : CTEnv := fun _ _ => do
  let _ ← queryParty 0 .toss; let _ ← qNet (.deliverBit b1)
  return decide ((← queryParty 0 .query) = some (.coin target))

example (κ : ℕ) (z : List Bool) :
    (∀ t ∈ [some (.coin true), some .abort],
      (exec coinTossProtocol (dummyAdversary 2 _ _) {0} (selectiveAbortEnv t) κ z).eval true =
        (2 : ℝ≥0∞)⁻¹ ∧
      (exec fcoin.toProtocol coinTossSim {0} (selectiveAbortEnv t) κ z).eval true = (2 : ℝ≥0∞)⁻¹ ∧
      advantage coinTossProtocol fcoin.toProtocol (dummyAdversary 2 _ _) coinTossSim {0}
        (selectiveAbortEnv t) κ z = 0) ∧
    (exec coinTossProtocol (dummyAdversary 2 _ _) ∅ forgedAbortEnv κ z).eval true = 1 ∧
    (exec coinTossProtocol (dummyAdversary 2 _ _) ∅ wrongBitAuthEnv κ z).eval true = 1 ∧
    (∀ b1 t : Bool, (exec coinTossProtocol (dummyAdversary 2 _ _) {1}
      (corruptRecvEnv b1 t) κ z).eval true = (2 : ℝ≥0∞)⁻¹) := by
  refine ⟨fun t ht => ?_, ?_, ?_, fun b1 t => ?_⟩
  · have hi : (exec fcoin.toProtocol coinTossSim {0} (selectiveAbortEnv t) κ z).eval true =
        (2 : ℝ≥0∞)⁻¹ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> (
        run_ideal selectiveAbortEnv
        rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
        run_ideal_step
        simp [PMF.pure_apply])
    exact ⟨by rw [eval_exec_coinToss_eq, hi], hi, advantage_coinToss_eq_zero _ _ _ _⟩
  · rw [eval_exec_coinToss_eq]; run_ideal forgedAbortEnv
  · rw [eval_exec_coinToss_eq]; run_ideal wrongBitAuthEnv
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.bind_apply, PMF.bind_apply,
      tsum_fintype, tsum_fintype, Fintype.sum_bool, Fintype.sum_bool]
    simp only [Bool.not_true, Bool.not_false]
    run_ideal_step
    simp [PMF.pure_apply, ENNReal.inv_two_add_inv_two]
  · rw [eval_exec_coinToss_eq]; run_ideal corruptRecvEnv; rw [eval_bind_bool]
    cases t <;> simp

-- 4. All 4 corruption sets and realization hierarchy.
example (Z : CTEnv) (κ : ℕ) (z : List Bool) (x : ℕ) :
    (∀ C ∈ ([∅, {0}, {1}, {0, 1}] : List (Finset (Fin 2))),
      (exec coinTossProtocol (dummyAdversary 2 _ _) C Z κ z).eval =
        (exec fcoin.toProtocol coinTossSim C Z κ z).eval ∧
      advantage coinTossProtocol fcoin.toProtocol (dummyAdversary 2 _ _) coinTossSim C Z κ z = 0) ∧
    EmulatesDummyWithin coinTossProtocol fcoin.toProtocol 4 (fun _ _ => 0) ∧
    EmulatesBlackBoxWithin coinTossProtocol fcoin.toProtocol 4 (fun _ _ _ => 0) ∧
    RealizesWithin coinTossProtocol fcoin (compSimPoly 4) (fun _ _ _ => 0) ∧
    (compSimPoly 4).eval x = 5 * x + 4 ∧ Realizes coinTossProtocol fcoin :=
  ⟨fun C _ => ⟨eval_exec_coinToss_eq C Z κ z, advantage_coinToss_eq_zero C Z κ z⟩,
   emulatesDummyWithin_coinToss, emulatesBlackBoxWithin_coinToss, realizesWithin_coinToss,
   by simp only [eval_compSimPoly, Polynomial.eval_ofNat]; omega, realizes_coinToss⟩

-- 5. Generic `compose_trans` witnesses (self + bit-flipping `flipFcom`).
example : Realizes (compose coinTossHybrid fcom.toProtocol) fcoin ∧
    RealizesWithin (compose coinTossHybrid fcom.toProtocol) fcoin
      ((compSimPoly 4).comp (Polynomial.X + compSimPoly (Polynomial.X.comp (Polynomial.X + 1) + 1)))
      (fun _ _ _ => 0) :=
  ⟨realizes_compose_coinToss (Emulates.refl fcom.toProtocol),
   realizesWithin_compose_coinToss (EmulatesWithin.refl fcom.toProtocol)⟩

private def flipIn : CommitmentInput → CommitmentInput | .commit b => .commit (!b) | x => x
private def flipOut : CommitmentOutput → CommitmentOutput | .opened b => .opened (!b) | x => x
private def flipSt : CommitmentState → CommitmentState
  | .idle => .idle | .active b p => .active (!b) p

private def flipFcom : Protocol 2 CommitmentInput CommitmentOutput
    CommitmentBackdoor (Option CommitmentOutput) := fun κ C => {
  State := CommitmentState, init := pure .idle
  handle
    | .inl (i, x) => fun s => (fun p => (p.1.map flipOut, p.2)) <$>
        ((fcom.toProtocol κ C).handle (.inl (i, flipIn x))).run s
    | .inr q => (fcom.toProtocol κ C).handle (.inr q) }

private def flipSim : FcomAdversary (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
    (RoutedNetR CommitmentOutput (Option CommitmentOutput)) := fun _ _ => {
  State := PUnit, init := pure .unit
  handle
    | .inl p => fun s => (·, s) <$> queryNet (.inl p)
    | .inr q => fun s => (fun r => (Sum.map id (Option.map flipOut) r, s)) <$> queryNet (.inr q) }

local macro "flip_simp" : tactic =>
  `(tactic| (
    simp only [flipFcom, fcom, fcomVal, IdealFunctionality.toProtocol, flipIn, flipOut, flipSt,
      ValComState.committed, ValComState.receiverView, ValComState.backdoorView,
      ValComState.applyOpen, ValComState.applyDeliverCommit, ValComState.applyDeliverOpen,
      ValComState.stepInput, ValComState.stepBackdoor, StateT.run,
      ProbOracleComp.sample_pure, map_pure, Sum.map_inr, Option.map_some, Option.map_none,
      Option.getD_some, Option.getD_none, Bool.not_not, Bool.false_eq_true, Bool.and_true,
      Bool.and_false, Bool.true_and, Bool.false_and, ↓reduceIte, Fin.isValue,
      show (1 : Fin 2) ≠ 0 by decide, Prod.map, id_eq]
    rfl))

private theorem flipFcom_realizes : Realizes flipFcom fcom := by
  have hD : EmulatesDummyWithin flipFcom fcom.toProtocol 1 (fun _ _ => 0) := by
    refine ⟨flipSim, fun _ _ => by rw [Polynomial.eval_one]; exact
        ⟨OracleComp.IsCostBounded.pure _ 1, fun q _ => by
          cases q <;> exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (OracleComp.IsCostBounded.query _) |>.mono (by simp)⟩,
      fun C Z _ _ κ z => ?_⟩
    have hst : ∀ q s, ((corruptRouter C (flipFcom κ C)).handle q).run (flipSt s.2) =
        Prod.map id (fun p => flipSt p.2) <$>
          ((execMachine fcom.toProtocol flipSim κ C).handle q).run s := by
      intro q ⟨_, s⟩; rcases q with ⟨i, x⟩ | ⟨i, x⟩ | bq
      · by_cases hi : i ∈ C
        · erw [corruptRouter_handle_inl_of_mem C _ hi, execMachine_handle_inl_of_mem _ _ _ _ hi,
            StateT.run_pure, map_pure]; rfl
        · erw [corruptRouter_handle_inl_of_notMem C _ hi,
            execMachine_handle_inl_of_notMem _ _ _ _ hi]
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases x <;>
            rcases s with _ | ⟨_, ⟨_ | _, _ | _, _ | _⟩⟩ <;> flip_simp
      · by_cases hi : i ∈ C
        · erw [corruptRouter_handle_inr_inl_of_mem C _ hi, StateT.run_map, execMachine_handle_inr]
          dsimp only [flipSim, StateT.run]
          rw [liftNet, Machine.liftRightProgram_map, Machine.liftRightProgram_query,
            Machine.runFrom_map, Machine.runFrom_query,
            corruptRouter_handle_inr_inl_of_mem C _ hi]
          erw [StateT.run_map]
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases x <;>
            rcases s with _ | ⟨_, ⟨_ | _, _ | _, _ | _⟩⟩ <;> flip_simp
        · erw [corruptRouter_handle_inr_inl_of_notMem C _ hi, StateT.run_pure,
            execMachine_handle_inr]
          dsimp only [flipSim, StateT.run]
          rw [liftNet, Machine.liftRightProgram_map, Machine.liftRightProgram_query,
            Machine.runFrom_map, Machine.runFrom_query,
            corruptRouter_handle_inr_inl_of_notMem C _ hi]
          erw [StateT.run_pure]; flip_simp
      · erw [corruptRouter_handle_inr_inr, StateT.run_map, execMachine_handle_inr]
        dsimp only [flipSim, StateT.run]
        rw [liftNet, Machine.liftRightProgram_map, Machine.liftRightProgram_query,
          Machine.runFrom_map, Machine.runFrom_query, corruptRouter_handle_inr_inr]
        erw [StateT.run_map]
        cases bq <;> rcases s with _ | ⟨_, ⟨_ | _, _ | _, _ | _⟩⟩ <;> flip_simp
    have heq : exec flipFcom (dummyAdversary 2 _ _) C Z κ z =
        exec fcom.toProtocol flipSim C Z κ z := by
      rw [exec_dummyAdversary, exec]
      have hrun := Machine.runFrom_map_state (corruptRouter C (flipFcom κ C))
        (execMachine fcom.toProtocol flipSim κ C) (fun p => flipSt p.2) hst (Z κ z) (.unit, .idle)
      change Machine.closeProgram ((corruptRouter C (flipFcom κ C)).link (Z κ z)) =
        Machine.closeProgram ((execMachine fcom.toProtocol flipSim κ C).link (Z κ z))
      simp only [Machine.link, corruptRouter, flipFcom, execMachine, Machine.comp, flipSim,
        liftAdversary, Machine.liftRight, fcom, IdealFunctionality.toProtocol, flipSt,
        ProbOracleComp.sample_pure, pure_bind] at hrun ⊢
      rw [hrun, Functor.map_map]; rfl
    rw [advantage, heq, Game.advantage_self]
  exact hD.emulatesWithin.emulates fun _ _ => negligible_zero

example : Realizes (compose coinTossHybrid flipFcom) fcoin :=
  realizes_compose_coinToss flipFcom_realizes

end CslibFrontierTests.Crypto.UCCoinTossing

/-!
## Module-mode client tests for strict-PPT UC Coin Tossing

Exercises concrete bit-level round-trips and off-image fallback decoding for all four certified
word ports (`coinTossPartyPort`, `coinTossBackPort`, `coinTossIdealNetPort`,
`coinTossRealNetPort`), instantiates `coinTossSimCertificate`, `coinTossSim_isReplyBounded`,
`coinTossSim_boundedState`, `isPPT_compSim_coinTossSim`, `eval_exec_coinToss_compSim_eq`,
`coinToss_witness`, and `coinToss_emulatesOn` with both `dummyAdversary` (at
`ctl := coinTossRealNetPort`) and a concrete stateful non-dummy strict-PPT scheduler adversary (at
a `Bool` control port), and checks non-vacuous fair-coin execution (`2⁻¹` probability for both
`some (.coin false)` and `some (.coin true)`) for honest-party (`C = ∅`) strict-PPT environments
(#8377, #5293).
-/

section

namespace CslibFrontierTests.Crypto.UCCoinTossingPPT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

private abbrev RealNetQ := RoutedNetQ 2 CoinTossInput CoinTossFullNetQ
private abbrev RealNetR := RoutedNetR CoinTossOutput CoinTossFullNetR

/-! ### 1. Concrete bit-level encodings, round-trips, and off-image fallbacks -/

-- Universal round-trip laws on every port.
example (q₁ : Fin 2 × CoinTossInput) (r₁ : Option CoinTossOutput)
    (q₂ : CoinTossBackdoor) (r₂ : Option CoinTossStatus)
    (q₃ : RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
    (r₃ : RoutedNetR CoinTossOutput (Option CoinTossStatus))
    (q₄ : RealNetQ) (r₄ : RealNetR) :
    coinTossPartyPort.queryDecoder.decode (coinTossPartyPort.query q₁) = q₁ ∧
    coinTossPartyPort.replyDecoder.decode (coinTossPartyPort.reply r₁) = r₁ ∧
    coinTossBackPort.queryDecoder.decode (coinTossBackPort.query q₂) = q₂ ∧
    coinTossBackPort.replyDecoder.decode (coinTossBackPort.reply r₂) = r₂ ∧
    coinTossIdealNetPort.queryDecoder.decode (coinTossIdealNetPort.query q₃) = q₃ ∧
    coinTossIdealNetPort.replyDecoder.decode (coinTossIdealNetPort.reply r₃) = r₃ ∧
    coinTossRealNetPort.queryDecoder.decode (coinTossRealNetPort.query q₄) = q₄ ∧
    coinTossRealNetPort.replyDecoder.decode (coinTossRealNetPort.reply r₄) = r₄ :=
  ⟨coinTossPartyPort.queryDecoder.decode_enc q₁,
   coinTossPartyPort.replyDecoder.decode_enc r₁,
   coinTossBackPort.queryDecoder.decode_enc q₂,
   coinTossBackPort.replyDecoder.decode_enc r₂,
   coinTossIdealNetPort.queryDecoder.decode_enc q₃,
   coinTossIdealNetPort.replyDecoder.decode_enc r₃,
   coinTossRealNetPort.queryDecoder.decode_enc q₄,
   coinTossRealNetPort.replyDecoder.decode_enc r₄⟩

-- Explicit bit-level encodings and off-image fallback decoding for `coinTossPartyPort`.
example :
    coinTossPartyPort.query (0, .toss) = [false, false] ∧
    coinTossPartyPort.query (0, .query) = [false, true] ∧
    coinTossPartyPort.query (1, .toss) = [true, true, false, false] ∧
    coinTossPartyPort.query (1, .query) = [true, true, false, true] ∧
    coinTossPartyPort.queryDecoder.decode [] = (0, .toss) ∧
    coinTossPartyPort.queryDecoder.decode [true, true] = (1, .toss) ∧
    coinTossPartyPort.queryDecoder.decode [true, true, true, true, false, true] = (0, .query) ∧
    coinTossPartyPort.reply none = [] ∧
    coinTossPartyPort.reply (some .abort) = [true] ∧
    coinTossPartyPort.reply (some (.coin false)) = [true, true, false] ∧
    coinTossPartyPort.reply (some (.coin true)) = [true, true, true] ∧
    coinTossPartyPort.replyDecoder.decode [false] = some .abort ∧
    coinTossPartyPort.replyDecoder.decode [true, false] = some (.coin false) ∧
    coinTossPartyPort.replyDecoder.decode [true, true] = some (.coin false) := by
  decide

-- Explicit bit-level encodings and off-image fallback decoding for `coinTossBackPort`.
example :
    coinTossBackPort.query .query = [] ∧
    coinTossBackPort.query .deliver0 = [true, false, false] ∧
    coinTossBackPort.query .deliver1 = [true, false, true] ∧
    coinTossBackPort.query .abort0 = [true, true, false] ∧
    coinTossBackPort.query .abort1 = [true, true, true] ∧
    coinTossBackPort.queryDecoder.decode [false] = .deliver0 ∧
    coinTossBackPort.queryDecoder.decode [true] = .deliver0 ∧
    coinTossBackPort.queryDecoder.decode [true, true] = .abort0 ∧
    coinTossBackPort.reply none = [] ∧
    coinTossBackPort.reply (some ⟨false, false, none⟩) =
      [true, true, false, false, true, false, false] ∧
    coinTossBackPort.reply (some ⟨true, false, some true⟩) =
      [true, true, true, false, true, false, false, true, true] ∧
    coinTossBackPort.replyDecoder.decode [false] = some ⟨false, false, none⟩ ∧
    coinTossBackPort.replyDecoder.decode [true] = some ⟨false, false, none⟩ := by
  decide

-- Explicit bit-level checks and off-image fallbacks for `coinTossIdealNetPort`.
example :
    coinTossIdealNetPort.query (.inl (0, .toss)) = [false, false, false] ∧
    coinTossIdealNetPort.query (.inl (1, .query)) = [false, true, true, false, true] ∧
    coinTossIdealNetPort.query (.inr .query) = [true] ∧
    coinTossIdealNetPort.query (.inr .deliver0) = [true, true, false, false] ∧
    coinTossIdealNetPort.query (.inr .abort1) = [true, true, true, true] ∧
    coinTossIdealNetPort.queryDecoder.decode [] = .inl (0, .toss) ∧
    coinTossIdealNetPort.queryDecoder.decode [true, false] = .inr .deliver0 ∧
    coinTossIdealNetPort.reply (.inl none) = [false] ∧
    coinTossIdealNetPort.reply (.inl (some (.coin true))) = [false, true, true, true] ∧
    coinTossIdealNetPort.reply (.inr none) = [true] ∧
    coinTossIdealNetPort.reply (.inr (some ⟨true, true, some false⟩)) =
      [true, true, true, true, false, true, true, false, true, false] ∧
    coinTossIdealNetPort.replyDecoder.decode [] = .inl none ∧
    coinTossIdealNetPort.replyDecoder.decode [true, false] = .inr (some ⟨false, false, none⟩) := by
  decide

-- Explicit bit-level query checks and off-image fallbacks for `coinTossRealNetPort`.
example :
    coinTossRealNetPort.query (.inl (0, .toss)) = [false, false, false] ∧
    coinTossRealNetPort.query (.inr (.inl .readBit)) = [true, false] ∧
    coinTossRealNetPort.query (.inr (.inl (.deliverBit false))) =
      [true, false, true, false, false] ∧
    coinTossRealNetPort.query (.inr (.inl (.deliverBit true))) = [true, false, true, false, true] ∧
    coinTossRealNetPort.query (.inr (.inl .abort0)) = [true, false, true, true, false] ∧
    coinTossRealNetPort.query (.inr (.inl .abort1)) = [true, false, true, true, true] ∧
    coinTossRealNetPort.query (.inr (.inr (.inl (0, .commit false)))) =
      [true, true, false, false, false, false] ∧
    coinTossRealNetPort.query (.inr (.inr (.inl (0, .commit true)))) =
      [true, true, false, false, false, true] ∧
    coinTossRealNetPort.query (.inr (.inr (.inl (0, .openCom)))) =
      [true, true, false, false, true, false] ∧
    coinTossRealNetPort.query (.inr (.inr (.inl (1, .query)))) =
      [true, true, false, true, true, false, true, true] ∧
    coinTossRealNetPort.query (.inr (.inr (.inr .query))) = [true, true, true] ∧
    coinTossRealNetPort.query (.inr (.inr (.inr .deliverCommit))) =
      [true, true, true, true, false] ∧
    coinTossRealNetPort.query (.inr (.inr (.inr .deliverOpen))) = [true, true, true, true, true] ∧
    coinTossRealNetPort.queryDecoder.decode [] = .inl (0, .toss) ∧
    coinTossRealNetPort.queryDecoder.decode [true] = .inr (.inl .readBit) ∧
    coinTossRealNetPort.queryDecoder.decode [true, true] = .inr (.inr (.inl (0, .commit false))) ∧
    coinTossRealNetPort.queryDecoder.decode [true, true, true, false] =
      .inr (.inr (.inr .deliverCommit)) := by
  repeat first | apply And.intro | rfl

-- Explicit bit-level reply checks and off-image fallbacks for `coinTossRealNetPort`.
example :
    coinTossRealNetPort.reply (.inl none) = [false] ∧
    coinTossRealNetPort.reply (.inl (some .abort)) = [false, true] ∧
    coinTossRealNetPort.reply (.inl (some (.coin true))) = [false, true, true, true] ∧
    coinTossRealNetPort.reply (.inr (.inl .ack)) = [true, false] ∧
    coinTossRealNetPort.reply (.inr (.inl (.bitMsg none))) = [true, false, true] ∧
    coinTossRealNetPort.reply (.inr (.inl (.bitMsg (some false)))) =
      [true, false, true, true, false] ∧
    coinTossRealNetPort.reply (.inr (.inl (.bitMsg (some true)))) =
      [true, false, true, true, true] ∧
    coinTossRealNetPort.reply (.inr (.inr (.inl none))) = [true, true, false] ∧
    coinTossRealNetPort.reply (.inr (.inr (.inl (some .receipt)))) = [true, true, false, true] ∧
    coinTossRealNetPort.reply (.inr (.inr (.inl (some (.opened false))))) =
      [true, true, false, true, true, false] ∧
    coinTossRealNetPort.reply (.inr (.inr (.inl (some (.opened true))))) =
      [true, true, false, true, true, true] ∧
    coinTossRealNetPort.reply (.inr (.inr (.inr none))) = [true, true, true] ∧
    coinTossRealNetPort.reply (.inr (.inr (.inr (some .receipt)))) = [true, true, true, true] ∧
    coinTossRealNetPort.reply (.inr (.inr (.inr (some (.opened true))))) =
      [true, true, true, true, true, true] ∧
    coinTossRealNetPort.replyDecoder.decode [] = .inl none ∧
    coinTossRealNetPort.replyDecoder.decode [true] = .inr (.inl .ack) ∧
    coinTossRealNetPort.replyDecoder.decode [true, true] = .inr (.inr (.inl none)) ∧
    coinTossRealNetPort.replyDecoder.decode [true, true, true, false] =
      .inr (.inr (.inr (some .receipt))) := by
  repeat first | apply And.intro | rfl

/-! ### 2. Concrete non-dummy strict-PPT adversary and honest environments (`C = ∅`) -/

private def bitCtlPort : WordPort Bool Bool := ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩

private def extractBit : RealNetR → Bool
  | .inr (.inl (.bitMsg (some b))) => b
  | _ => false

private def isCoin (target : Bool) : Option CoinTossOutput → Bool
  | some (.coin b) => b == target
  | _ => false

/-- Stateful non-dummy real adversary over `bitCtlPort`: on `false`, schedules the complete honest
Blum message sequence and caches receiver `1`'s bit; on `true`, returns the cached bit. -/
private def scheduleAdv :
    ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Bool Bool :=
  fun _ _ => {
    State := Bool
    init := pure false
    handle q s :=
      if q then
        pure (s, s)
      else do
        let _ ← queryNet (.inr (.inr (.inr .deliverCommit)))
        let r ← queryNet (.inr (.inl .readBit))
        let b := extractBit r
        let _ ← queryNet (.inr (.inl (.deliverBit b)))
        let _ ← queryNet (.inr (.inr (.inr .deliverOpen)))
        return (b, b) }

private def scheduleEnv (target : Bool) : Environment 2 CoinTossInput CoinTossOutput Bool Bool :=
  fun _ _ => do
    let _ ← queryParty 0 .toss
    let _ ← queryParty 1 .toss
    let _ ← queryAdv false
    let o0 ← queryParty 0 .query
    return isCoin target o0

private def honestDummyEnv (target : Bool) :
    Environment 2 CoinTossInput CoinTossOutput RealNetQ RealNetR :=
  fun _ _ => do
    let _ ← queryParty 0 .toss
    let _ ← queryParty 1 .toss
    let _ ← queryAdv (.inr (.inr (.inr .deliverCommit)))
    let r ← queryAdv (.inr (.inl .readBit))
    let b := extractBit r
    let _ ← queryAdv (.inr (.inl (.deliverBit b)))
    let _ ← queryAdv (.inr (.inr (.inr .deliverOpen)))
    let o0 ← queryParty 0 .query
    return isCoin target o0

private abbrev chParty : Unit ⊕ Unit := .inl ()
private abbrev chAdv : Unit ⊕ Unit := .inr ()

private theorem finite_realNetR : Finite RealNetR := by
  have : Finite CoinTossOutput := finite_coinTossOutput
  have : Finite CoinTossNetR := finite_coinTossNetR
  have : Finite CommitmentOutput := finite_commitmentOutput
  infer_instance

private theorem isPPT_constQuery {Op α : Type} [DecidableEq Op] [Finite Op]
    {encIn : α ↪ List Bool} (op : Op) (req : List Bool) {lim : α → ℕ}
    (hlim : ComputableInPolyTime lim encIn encUnary) :
    IsOraclePPTOn (Operation := Op) encIn encBits
      (fun a => List.take (lim a) <$>
        ProbOracleComp.query (spec := fun _ : Op × List Bool => List Bool) (op, req)) :=
  IsOraclePPTOn.query_take op
    (ComputableInPolyTime.const (encIn := encIn) (encOut := encBits) req) hlim

private theorem isPPT_ignoreThen {Op α β : Type} [DecidableEq Op] [Finite Op]
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} (op : Op) (req : List Bool) {lim : α → ℕ}
    (hlim : ComputableInPolyTime lim encIn encUnary) {k : α → FunctionOracleComp Op β}
    (hk : IsOraclePPTOn (Operation := Op) encIn encOut k) :
    IsOraclePPTOn (Operation := Op) encIn encOut (fun a => do
      let _ ← List.take (lim a) <$>
        ProbOracleComp.query (spec := fun _ : Op × List Bool => List Bool) (op, req)
      k a) :=
  (isPPT_constQuery op req hlim).bind_with (hk.preprocess (ComputableInPolyTime.fst encIn encBits))

private theorem scheduleAdv_isPPT : scheduleAdv.IsPPT coinTossRealNetPort bitCtlPort := by
  have : Finite RealNetR := finite_realNetR
  let CallT := PPTParam 2 × (Unit × List Bool) × List Bool
  let encCall := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hlim : ComputableInPolyTime (fun x : CallT => x.1.replyBound) encCall encUnary := by
    unfold CallT encCall encHandlerCall; fun_prop
  have hq : ComputableInPolyTime (fun x : CallT => Decoder.bool.decode x.2.1.2) encCall encBool :=
    Decoder.bool.computableInPolyTime.comp (by unfold CallT encCall encHandlerCall; fun_prop)
  have hs : ComputableInPolyTime (fun x : CallT => Decoder.bool.decode x.2.2) encCall encBool :=
    Decoder.bool.computableInPolyTime.comp (by unfold CallT encCall encHandlerCall; fun_prop)
  have hextract : ComputableInPolyTime
      (fun w : List Bool => extractBit (coinTossRealNetPort.replyDecoder.decode w))
      encBits encBool :=
    (ComputableInPolyTime.of_finite extractBit).comp
      coinTossRealNetPort.replyDecoder.computableInPolyTime
  have hlim' : ComputableInPolyTime (fun p : CallT × Bool => p.1.1.replyBound)
      (encProd encCall encBool) encUnary :=
    hlim.comp (ComputableInPolyTime.fst encCall encBool)
  let cont : CallT → Bool → FunctionOracleComp Unit (List Bool × List Bool) := fun x b => do
    let _ ← List.take x.1.replyBound <$> ProbOracleComp.query
      ((), coinTossRealNetPort.query (.inr (.inl (.deliverBit b))))
    let _ ← List.take x.1.replyBound <$> ProbOracleComp.query
      ((), coinTossRealNetPort.query (.inr (.inr (.inr .deliverOpen))))
    return (encBool b, encBool b)
  have hCont : IsOraclePPTOn (Operation := Unit) (encProd encCall encBool)
      (encProd encBits encBits) (fun p => cont p.1 p.2) :=
    IsOraclePPTOn.finite_cases (tagEncoding := encBool) (tag := Prod.snd)
      (branch := fun b p => cont p.1 b) (ComputableInPolyTime.snd encCall encBool) fun b =>
        isPPT_ignoreThen () (coinTossRealNetPort.query (.inr (.inl (.deliverBit b)))) hlim' <|
          isPPT_ignoreThen () (coinTossRealNetPort.query (.inr (.inr (.inr .deliverOpen)))) hlim' <|
            (ComputableInPolyTime.const (encIn := encProd encCall encBool)
              (encOut := encProd encBits encBits) (encBool b, encBool b)).isPPTOn.isOraclePPTOn
                (Operation := Unit) |>.congr fun _ _ _ _ => rfl
  let hRead := (isPPT_constQuery () (coinTossRealNetPort.query (.inr (.inl .readBit))) hlim).map
    hextract
  have hFalse := isPPT_ignoreThen ()
    (coinTossRealNetPort.query (.inr (.inr (.inr .deliverCommit)))) hlim
    (hRead.bind_with (second := cont) hCont)
  have hTrue : IsOraclePPTOn (Operation := Unit) encCall (encProd encBits encBits)
      (fun x => pure (encBool (Decoder.bool.decode x.2.2), encBool (Decoder.bool.decode x.2.2))) :=
    ((hs.encoding_comp.prod hs.encoding_comp).isPPTOn.isOraclePPTOn (Operation := Unit)).congr
      fun _ _ _ _ => rfl
  refine ⟨{
    codec := fun _ _ => ⟨encBool, Decoder.bool.decode, Decoder.bool.decode_enc⟩
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
      (encBool false)).isPPTOn
    normalize := Decoder.bool.computableInPolyTime.encoding_comp.comp
      (ComputableInPolyTime.snd (encPPTParam 2) encBits)
    handle := (IsOraclePPTOn.cond hq hTrue hFalse).congr fun x _ _ _ => by
      dsimp only [wordHandle]
      erw [ProbOracleComp.runWith_map]
      cases hqb : Decoder.bool.decode x.2.1.2 <;>
        (simp only [hqb, ↓reduceIte, Bool.false_eq_true, cont, scheduleAdv, bitCtlPort,
          StateT.run, ProbOracleComp.lowerWith, WordInterface.net, WordInterface.lowerQuery,
          queryNet, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
          ProbOracleComp.simulate_pure, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map,
          PMF.bind_map, Function.comp_def]
         rfl)
    growth _ _ := 0
    growth_poly := PolyBounded.const 0
    preserve _ _ _ r hr := by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact le_rfl }⟩

private theorem scheduleEnv_isPPT (target : Bool) :
    (scheduleEnv target).IsPPT coinTossPartyPort bitCtlPort := by
  have : Finite CoinTossOutput := finite_coinTossOutput
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hcoin : ComputableInPolyTime
      (fun w : List Bool => isCoin target (coinTossPartyPort.replyDecoder.decode w))
      encBits encBool :=
    (ComputableInPolyTime.of_finite (isCoin target)).comp
      coinTossPartyPort.replyDecoder.computableInPolyTime
  have hprog :=
    isPPT_ignoreThen chParty (coinTossPartyPort.query (0, .toss)) hlim <|
      isPPT_ignoreThen chParty (coinTossPartyPort.query (1, .toss)) hlim <|
        isPPT_ignoreThen chAdv (bitCtlPort.query false) hlim <|
          (isPPT_constQuery chParty (coinTossPartyPort.query (0, .query)) hlim).map hcoin
  exact hprog.congr fun _ _ _ _ => by
    simp [scheduleEnv, chParty, chAdv, queryParty, queryAdv, ProbOracleComp.lowerWith,
      WordInterface.exec, WordInterface.sum, WordInterface.net, WordInterface.lowerQuery,
      map_eq_bind_pure_comp, bind_assoc]

private theorem honestDummyEnv_isPPT (target : Bool) :
    (honestDummyEnv target).IsPPT coinTossPartyPort coinTossRealNetPort := by
  have : Finite RealNetR := finite_realNetR
  have : Finite CoinTossOutput := finite_coinTossOutput
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hextract : ComputableInPolyTime
      (fun w : List Bool => extractBit (coinTossRealNetPort.replyDecoder.decode w))
      encBits encBool :=
    (ComputableInPolyTime.of_finite extractBit).comp
      coinTossRealNetPort.replyDecoder.computableInPolyTime
  have hcoin : ComputableInPolyTime
      (fun w : List Bool => isCoin target (coinTossPartyPort.replyDecoder.decode w))
      encBits encBool :=
    (ComputableInPolyTime.of_finite (isCoin target)).comp
      coinTossPartyPort.replyDecoder.computableInPolyTime
  have hlim' : ComputableInPolyTime (fun p : EnvParam × Bool => p.1.replyBound)
      (encProd encEnvParam encBool) encUnary :=
    hlim.comp (ComputableInPolyTime.fst encEnvParam encBool)
  let cont : EnvParam → Bool → FunctionOracleComp (Unit ⊕ Unit) Bool := fun e b => do
    let _ ← List.take e.replyBound <$> ProbOracleComp.query
      (chAdv, coinTossRealNetPort.query (.inr (.inl (.deliverBit b))))
    let _ ← List.take e.replyBound <$> ProbOracleComp.query
      (chAdv, coinTossRealNetPort.query (.inr (.inr (.inr .deliverOpen))))
    (fun w => isCoin target (coinTossPartyPort.replyDecoder.decode w)) <$>
      (List.take e.replyBound <$> ProbOracleComp.query
        (chParty, coinTossPartyPort.query (0, .query)))
  have hCont : IsOraclePPTOn (Operation := Unit ⊕ Unit) (encProd encEnvParam encBool) encBool
      (fun p => cont p.1 p.2) :=
    IsOraclePPTOn.finite_cases (tagEncoding := encBool) (tag := Prod.snd)
      (branch := fun b p => cont p.1 b) (ComputableInPolyTime.snd encEnvParam encBool) fun b =>
        isPPT_ignoreThen chAdv (coinTossRealNetPort.query (.inr (.inl (.deliverBit b)))) hlim' <|
          isPPT_ignoreThen chAdv
            (coinTossRealNetPort.query (.inr (.inr (.inr .deliverOpen)))) hlim' <|
            (isPPT_constQuery chParty (coinTossPartyPort.query (0, .query)) hlim').map hcoin
  let hRead := (isPPT_constQuery chAdv
    (coinTossRealNetPort.query (.inr (.inl .readBit))) hlim).map hextract
  have hprog :=
    isPPT_ignoreThen chParty (coinTossPartyPort.query (0, .toss)) hlim <|
      isPPT_ignoreThen chParty (coinTossPartyPort.query (1, .toss)) hlim <|
        isPPT_ignoreThen chAdv
          (coinTossRealNetPort.query (.inr (.inr (.inr .deliverCommit)))) hlim
          (hRead.bind_with (second := cont) hCont)
  exact hprog.congr fun _ _ _ _ => by
    simp [honestDummyEnv, cont, chParty, chAdv, queryParty, queryAdv, ProbOracleComp.lowerWith,
      WordInterface.exec, WordInterface.sum, WordInterface.net, WordInterface.lowerQuery,
      map_eq_bind_pure_comp, bind_assoc]

private theorem absorb_scheduleEnv (target : Bool) :
    absorbAdversary (∅ : Finset (Fin 2)) scheduleAdv (scheduleEnv target) =
      honestDummyEnv target := by
  funext κ z
  simp only [absorbAdversary, scheduleEnv, honestDummyEnv, scheduleAdv, liftAdversary,
    Machine.link, Machine.liftRight, queryParty, queryAdv, queryNet, StateT.run,
    ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
    Machine.liftRightProgram_pure, Bool.false_eq_true, ↓reduceIte, map_bind, bind_assoc,
    map_pure]
  rfl

private theorem eval_honestDummyEnv (target : Bool) (κ : ℕ) (z : List Bool) :
    (exec coinTossProtocol (dummyAdversary 2 _ _) ∅ (honestDummyEnv target) κ z).eval true =
      (2 : ℝ≥0∞)⁻¹ := by
  rw [eval_exec_coinToss_eq, eval_exec_fcoin_coinTossSim]
  simp only [honestDummyEnv, queryParty, queryAdv, extractBit, isCoin,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    coinTossIdealStep_inl, coinTossIdealStep_inr_inr,
    runFcoin_pure, runFcoin_bind, runFcoin_sample, runFcoin_q_inr,
    pollFcoin, coinTossSim, simEnsureReceiverBit, simFinishOpen, syncHonestCommitter,
    ValComState.applyDeliverCommit, ValComState.applyDeliverOpen, fcoin, StateT.run,
    ValComState.committed, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map, PMF.pure_bind, PMF.bind_bind, PMF.bind_const, Finset.notMem_empty,
    not_false_eq_true, ↓reduceIte, decide_false, Bool.false_eq_true, Bool.not_true,
    Bool.not_false, Bool.and_true, Bool.or_true, Bool.false_or, Option.bind_some,
    Option.getD_some, Option.map_some, Option.isNone_none, show (1 : Fin 2) ≠ 0 by decide,
    and_self, false_or, eq_self, Function.comp_def]
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  cases target <;> simp [PMF.pure_apply]

/-! ### 3. End-to-end instantiation of `coinToss_emulatesOn` and certificates -/

-- Direct check of `coinTossSimCertificate` bounds, `compSim` closure, and the `handle true`
-- cache-read branch of `scheduleAdv` from an arbitrary supplied state bit `b`.
example (κ : ℕ) (C : Finset (Fin 2)) (s : CoinTossSimState) (b : Bool) :
    ((coinTossSimCertificate.codec κ C).enc s).length ≤ 25 ∧
    Machine.IsReplyBounded coinTossSim
      (WordInterface.net coinTossIdealNetPort) (WordInterface.net coinTossRealNetPort) ∧
    (compSim coinTossSim scheduleAdv).IsPPT coinTossIdealNetPort bitCtlPort ∧
    ((scheduleAdv κ C).handle true).run b = pure (b, b) :=
  ⟨coinTossSim_boundedState κ C s, coinTossSim_isReplyBounded,
    isPPT_compSim_coinTossSim bitCtlPort scheduleAdv_isPPT, rfl⟩

-- Non-vacuous instantiation with `dummyAdversary` at `ctl := coinTossRealNetPort`, confirming
-- probability `2⁻¹` for both `some (.coin false)` and `some (.coin true)` under `C = ∅`.
example (target : Bool) (κ : ℕ) (z : List Bool) :
    (∃ S, Computational.Witness coinTossPartyPort coinTossRealNetPort
        (coinTossSource RealNetQ RealNetR) (coinTossTarget RealNetQ RealNetR)
        coinTossProtocol fcoin.toProtocol (dummyAdversary 2 RealNetQ RealNetR) S ∧
      (coinTossTarget RealNetQ RealNetR).Tests coinTossPartyPort coinTossRealNetPort S ∅
        (honestDummyEnv target) ∧
      Computational.Close
        (exec coinTossProtocol (dummyAdversary 2 RealNetQ RealNetR) ∅ (honestDummyEnv target))
        (exec fcoin.toProtocol S ∅ (honestDummyEnv target))) ∧
    (exec coinTossProtocol (dummyAdversary 2 _ _) ∅ (honestDummyEnv target) κ z).eval true =
      (2 : ℝ≥0∞)⁻¹ :=
  ⟨let hElig : (coinTossSource RealNetQ RealNetR).Eligible coinTossRealNetPort
      (dummyAdversary 2 RealNetQ RealNetR) :=
    ⟨Adversary.isPPT_dummyAdversary 2 coinTossRealNetPort, trivial⟩
   let hTest : (coinTossSource RealNetQ RealNetR).Tests coinTossPartyPort coinTossRealNetPort
      (dummyAdversary 2 RealNetQ RealNetR) ∅ (honestDummyEnv target) :=
    ⟨honestDummyEnv_isPPT target, trivial⟩
   match coinToss_emulatesOn coinTossRealNetPort (dummyAdversary 2 RealNetQ RealNetR) hElig with
   | ⟨S, hW⟩ =>
     ⟨S, hW, hW.carry ∅ (honestDummyEnv target) hTest, hW.close ∅ (honestDummyEnv target) hTest⟩,
   eval_honestDummyEnv target κ z⟩

-- Existential instantiation of `coinToss_emulatesOn` with the non-dummy `scheduleAdv` at
-- `ctl := bitCtlPort` for both `target : Bool`.
example (target : Bool) :
    ∃ S, Computational.Witness coinTossPartyPort bitCtlPort
        (coinTossSource Bool Bool) (coinTossTarget Bool Bool)
        coinTossProtocol fcoin.toProtocol scheduleAdv S ∧
      (coinTossTarget Bool Bool).Eligible bitCtlPort S ∧
      (coinTossTarget Bool Bool).Tests coinTossPartyPort bitCtlPort S ∅ (scheduleEnv target) ∧
      Computational.Close
        (exec coinTossProtocol scheduleAdv ∅ (scheduleEnv target))
        (exec fcoin.toProtocol S ∅ (scheduleEnv target)) := by
  have hElig : (coinTossSource Bool Bool).Eligible bitCtlPort scheduleAdv :=
    ⟨scheduleAdv_isPPT, trivial⟩
  have hTest : (coinTossSource Bool Bool).Tests coinTossPartyPort bitCtlPort
      scheduleAdv ∅ (scheduleEnv target) :=
    ⟨scheduleEnv_isPPT target, trivial⟩
  obtain ⟨S, hW⟩ := coinToss_emulatesOn bitCtlPort scheduleAdv hElig
  exact ⟨S, hW, hW.eligible, hW.carry ∅ (scheduleEnv target) hTest,
    hW.close ∅ (scheduleEnv target) hTest⟩

/-- Non-vacuous fair-coin execution witness on a non-dummy `Bool` control port (`C = ∅`, honest
schedule without invoking the separate cache-read command): exhibits a strict-PPT adversary `A`,
its designated `compSim coinTossSim A` simulator witness `S`, and strict-PPT environments
`Z target` checking `some (.coin target)` with exact pointwise law equality
(`eval_exec_coinToss_compSim_eq`), zero sampled advantage on empty auxiliary input, and probability
`2⁻¹` for both `target = false` and `target = true` (#8377, #5293). -/
theorem coinToss_nonvacuous_fairCoin :
    let ctl : WordPort Bool Bool := ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩
    ∃ (A : ExecAdversary 2 CoinTossInput CoinTossOutput
        CoinTossFullNetQ CoinTossFullNetR Bool Bool)
      (S : ExecAdversary 2 CoinTossInput CoinTossOutput
        CoinTossBackdoor (Option CoinTossStatus) Bool Bool)
      (Z : Bool → Environment 2 CoinTossInput CoinTossOutput Bool Bool),
      (coinTossSource Bool Bool).Eligible ctl A ∧
      Computational.Witness coinTossPartyPort ctl
        (coinTossSource Bool Bool) (coinTossTarget Bool Bool)
        coinTossProtocol fcoin.toProtocol A S ∧
      ∀ target κ z,
        (coinTossSource Bool Bool).Tests coinTossPartyPort ctl A ∅ (Z target) ∧
        (coinTossTarget Bool Bool).Tests coinTossPartyPort ctl S ∅ (Z target) ∧
        (exec coinTossProtocol A ∅ (Z target) κ z).eval =
          (exec fcoin.toProtocol S ∅ (Z target) κ z).eval ∧
        Game.advantage
          (Computational.sampled (exec coinTossProtocol A ∅ (Z target)) (fun _ => pure []) κ)
          (Computational.sampled (exec fcoin.toProtocol S ∅ (Z target)) (fun _ => pure []) κ) = 0 ∧
        (exec coinTossProtocol A ∅ (Z target) κ z).eval true = (2 : ℝ≥0∞)⁻¹ ∧
        (exec fcoin.toProtocol S ∅ (Z target) κ z).eval true = (2 : ℝ≥0∞)⁻¹ := by
  have hElig : (coinTossSource Bool Bool).Eligible bitCtlPort scheduleAdv :=
    ⟨scheduleAdv_isPPT, trivial⟩
  have hW := coinToss_witness bitCtlPort hElig
  refine ⟨scheduleAdv, compSim coinTossSim scheduleAdv, scheduleEnv, hElig, hW,
    fun target κ z => ?_⟩
  have hTest : (coinTossSource Bool Bool).Tests coinTossPartyPort bitCtlPort
      scheduleAdv ∅ (scheduleEnv target) :=
    ⟨scheduleEnv_isPPT target, trivial⟩
  have hEq := eval_exec_coinToss_compSim_eq scheduleAdv ∅ (scheduleEnv target) κ z
  have hReal :
      (exec coinTossProtocol scheduleAdv ∅ (scheduleEnv target) κ z).eval true =
        (2 : ℝ≥0∞)⁻¹ := by
    rw [exec_eq_exec_dummy coinTossProtocol scheduleAdv, absorb_scheduleEnv]
    exact eval_honestDummyEnv target κ z
  have hAdv :
      Game.advantage
        (Computational.sampled (exec coinTossProtocol scheduleAdv ∅ (scheduleEnv target))
          (fun _ => pure []) κ)
        (Computational.sampled
          (exec fcoin.toProtocol (compSim coinTossSim scheduleAdv) ∅ (scheduleEnv target))
          (fun _ => pure []) κ) = 0 := by
    simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
      eval_exec_coinToss_compSim_eq scheduleAdv ∅ (scheduleEnv target) κ [], Game.advantage_self]
  exact ⟨hTest, hW.carry ∅ (scheduleEnv target) hTest, hEq, hAdv, hReal, hEq ▸ hReal⟩

end CslibFrontierTests.Crypto.UCCoinTossingPPT

end

/-!
## Module-mode client tests for concrete `fcoin` bounds and separations
-/

section ConcreteCoinTossing

namespace CslibFrontierTests.Crypto.UCCoinTossingConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

private def fcoinWith (coinDraw : ProbComp Bool) :
    IdealFunctionality 2 CoinTossInput CoinTossOutput CoinTossBackdoor (Option CoinTossStatus) where
  State := CoinTossState
  init := fcoin.init
  onInput i x s :=
    if i = 0 then match x with
      | .toss =>
        if s.started0 then pure (none, s)
        else if s.started1 && s.coin.isNone then do
          let c ← coinDraw; return (none, { s with started0 := true, coin := some c })
        else pure (none, { s with started0 := true })
      | .query => (fcoin.onInput 0 .query).run s
    else match x with
      | .toss =>
        if s.started1 then pure (none, s)
        else if s.started0 && s.coin.isNone then do
          let c ← coinDraw; return (none, { s with started1 := true, coin := some c })
        else pure (none, { s with started1 := true })
      | .query => (fcoin.onInput 1 .query).run s
  onBackdoor := fcoin.onBackdoor

private noncomputable def coinGuessGameWith (coinDraw : ProbComp Bool) {AdvQ AdvR : Type}
    (A : FcoinAdversary AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR) (κ : ℕ) : Game :=
  (Machine.closeEval do
    let s ← ProbOracleComp.sample (execMachine (fcoinWith coinDraw).toProtocol A κ C).init
    (execMachine (fcoinWith coinDraw).toProtocol A κ C).runFrom (Z κ z) s).map
    fun ⟨g, _, sF⟩ => match sF.coin with
      | some c => decide (g = c && !sF.deliv0)
      | none => false

private def probeAdv :
    FcoinAdversary (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
      (RoutedNetR CoinTossOutput (Option CoinTossStatus)) := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun q => StateT.lift do
      let _ ← queryNet (.inr .query)
      queryNet q }

private def sampleEnv :
    Environment 2 CoinTossInput CoinTossOutput (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
      (RoutedNetR CoinTossOutput (Option CoinTossStatus)) := fun _ _ => do
  let _ ← queryParty 0 .toss
  let _ ← queryAdv (.inl (1, .toss))
  let _ ← queryAdv (.inr .deliver0)
  let r ← queryParty 0 .query
  pure (match r with | some (.coin b) => b | _ => false)

private def postDelivEnv :
    Environment 2 CoinTossInput CoinTossOutput (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
      (RoutedNetR CoinTossOutput (Option CoinTossStatus)) := fun _ _ => do
  let _ ← queryParty 0 .toss
  let _ ← queryAdv (.inl (1, .toss))
  let _ ← queryAdv (.inr .deliver0)
  let _ ← queryParty 0 .query
  pure true

private def corrupt0GuessAttack :
    Environment 2 CoinTossInput CoinTossOutput (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
      (RoutedNetR CoinTossOutput (Option CoinTossStatus)) := fun _ _ => do
  let _ ← queryAdv (.inl (0, .toss))
  let _ ← queryParty 1 .toss
  let r ← queryAdv (.inr .query)
  pure (match r with | .inr (some st) => st.coin.getD false | _ => false)

private def ucState (coinDraw : ProbComp Bool) {AdvQ AdvR : Type} (A : FcoinAdversary AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) (a : (A κ C).State) (s : CoinTossState) :
    (execMachine (fcoinWith coinDraw).toProtocol A κ C).State :=
  (a, s)

private theorem eval_fcoinWith_init {AdvQ AdvR : Type} (coinDraw : ProbComp Bool)
    (A : FcoinAdversary AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2))
    (a : (A κ C).State) (hA : (A κ C).init = pure a) :
    (execMachine (fcoinWith coinDraw).toProtocol A κ C).init.eval =
      PMF.pure (ucState coinDraw A κ C a
        { corrupt0 := decide ((0 : Fin 2) ∈ C), corrupt1 := decide ((1 : Fin 2) ∈ C) }) := by
  dsimp only [execMachine, Machine.comp, corruptRouter, fcoinWith, fcoin,
    IdealFunctionality.toProtocol, liftAdversary, Machine.liftRight, ucState]
  rw [hA]
  uc_norm

private theorem fcoinWith_toss0_run {AdvQ AdvR : Type} (coinDraw : ProbComp Bool)
    (A : FcoinAdversary AdvQ AdvR) (κ : ℕ) (a : (A κ ({1} : Finset (Fin 2))).State) :
    ((execMachine (fcoinWith coinDraw).toProtocol A κ ({1} : Finset (Fin 2))).handle
        (.inl (0, .toss))).run
        (ucState coinDraw A κ {1} a { corrupt0 := false, corrupt1 := true }) =
      pure (none, ucState coinDraw A κ {1} a
        { corrupt0 := false, corrupt1 := true, started0 := true }) := by
  rw [execMachine_handle_inl_of_notMem _ _ _ _ (by decide)]
  dsimp only [IdealFunctionality.toProtocol, fcoinWith, fcoin, StateT.run, StateT.pure, ucState]
  uc_norm

private theorem fcoinWith_probe_toss1_run (coinDraw : ProbComp Bool) (κ : ℕ) :
    Machine.closeEval
        (((execMachine (fcoinWith coinDraw).toProtocol probeAdv κ ({1} : Finset (Fin 2))).handle
            (.inr (.inl (1, .toss)))).run
          (ucState coinDraw probeAdv κ {1} ()
            { corrupt0 := false, corrupt1 := true, started0 := true })) =
      coinDraw.eval.map fun c =>
        (.inl none, ucState coinDraw probeAdv κ {1} ()
          { corrupt0 := false, corrupt1 := true, started0 := true, started1 := true,
            coin := some c }) := by
  rw [execMachine_handle_inr]
  dsimp only [probeAdv, liftAdversary, Machine.liftRight, ucState]
  uc_norm
  dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fcoinWith, fcoin]
  simp only [show (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) by decide, show (1 : Fin 2) ≠ 0 by decide,
    ↓reduceIte, StateT.run_map]
  dsimp only [StateT.run]
  uc_norm [Option.isNone_none, Bool.false_eq_true, Bool.true_and, ↓reduceIte, PMF.bind_pure_comp]

private theorem fcoinWith_query0_run {AdvQ AdvR : Type} (coinDraw : ProbComp Bool)
    (A : FcoinAdversary AdvQ AdvR) (κ : ℕ) (a : (A κ ({1} : Finset (Fin 2))).State)
    (c : Bool) :
    ((execMachine (fcoinWith coinDraw).toProtocol A κ ({1} : Finset (Fin 2))).handle
        (.inl (0, .query))).run
        (ucState coinDraw A κ {1} a
          { corrupt0 := false, corrupt1 := true, started0 := true, started1 := true,
            coin := some c, deliv0 := true }) =
      pure (some (.coin c), ucState coinDraw A κ {1} a
        { corrupt0 := false, corrupt1 := true, started0 := true, started1 := true,
          coin := some c, deliv0 := true }) := by
  rw [execMachine_handle_inl_of_notMem _ _ _ _ (by decide)]
  dsimp only [IdealFunctionality.toProtocol, fcoinWith, fcoin, StateT.run, StateT.pure, ucState]
  simp

private theorem execMachine_probeAdv_deliver0 (coinDraw : ProbComp Bool) (κ : ℕ) (c : Bool) :
    ((execMachine (fcoinWith coinDraw).toProtocol probeAdv κ ({1} : Finset (Fin 2))).handle
        (.inr (.inr .deliver0))).run
        (ucState coinDraw probeAdv κ {1} ()
          { corrupt0 := false, corrupt1 := true, started0 := true, started1 := true,
            coin := some c }) =
      pure (.inr none, ucState coinDraw probeAdv κ {1} ()
        { corrupt0 := false, corrupt1 := true, started0 := true, started1 := true,
          coin := some c, deliv0 := true }) := by
  rw [execMachine_handle_inr]
  dsimp only [probeAdv, liftAdversary, Machine.liftRight, ucState]
  uc_norm

private theorem eval_fcoinWith_probeAdv_runFrom (coinDraw : ProbComp Bool) (κ : ℕ)
    (ret : Option CoinTossOutput → Bool) :
    Machine.closeEval
        ((execMachine (fcoinWith coinDraw).toProtocol probeAdv κ ({1} : Finset (Fin 2))).runFrom
          (do
            let _ ← queryParty 0 .toss
            let _ ← queryAdv (.inl (1, .toss))
            let _ ← queryAdv (.inr .deliver0)
            let r ← queryParty 0 .query
            pure (ret r))
          (ucState coinDraw probeAdv κ {1} () { corrupt0 := false, corrupt1 := true })) =
      coinDraw.eval.map fun c =>
        (ret (some (.coin c)),
          ucState coinDraw probeAdv κ {1} ()
            { corrupt0 := false, corrupt1 := true, started0 := true, started1 := true,
              coin := some c, deliv0 := true }) := by
  dsimp only [queryParty, queryAdv]
  rw [Machine.runFrom_query_bind_of_pure _ (fcoinWith_toss0_run coinDraw probeAdv κ ()),
    Machine.closeEval_runFrom_query_bind, fcoinWith_probe_toss1_run coinDraw κ, PMF.bind_map]
  refine congrArg (PMF.bind coinDraw.eval) (funext fun c => ?_)
  rw [Function.comp_apply,
    Machine.runFrom_query_bind_of_pure _ (execMachine_probeAdv_deliver0 coinDraw κ c),
    Machine.runFrom_query_bind_of_pure _ (fcoinWith_query0_run coinDraw probeAdv κ () c),
    Machine.runFrom_pure, Machine.closeEval_pure]
  rfl

private theorem succProbability_corrupt0GuessAttack_eq_one (κ : ℕ) (z : List Bool) :
    Game.succProbability
        (coinGuessGame (dummyAdversary 2 _ _) {0} z corrupt0GuessAttack κ) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  change coinGuessGameWith unifBool (dummyAdversary 2 _ _) {0} z corrupt0GuessAttack κ =
    PMF.pure true
  let A := dummyAdversary 2 (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
    (RoutedNetR CoinTossOutput (Option CoinTossStatus))
  let a : (A κ ({0} : Finset (Fin 2))).State := (.unit : PUnit)
  have hinit :
      (execMachine (fcoinWith unifBool).toProtocol A κ ({0} : Finset (Fin 2))).init.eval =
        PMF.pure (ucState unifBool A κ {0} a { corrupt0 := true, corrupt1 := false }) := by
    have h0 := eval_fcoinWith_init unifBool A κ {0} a rfl
    simpa only [show decide ((0 : Fin 2) ∈ ({0} : Finset (Fin 2))) = true by decide,
      show decide ((1 : Fin 2) ∈ ({0} : Finset (Fin 2))) = false by decide] using h0
  have hs1 :
      ((execMachine (fcoinWith unifBool).toProtocol A κ ({0} : Finset (Fin 2))).handle
          (.inr (.inl (0, .toss)))).run
          (ucState unifBool A κ {0} a { corrupt0 := true, corrupt1 := false }) =
        pure (.inl none, ucState unifBool A κ {0} a
          { corrupt0 := true, corrupt1 := false, started0 := true }) := by
    rw [execMachine_handle_inr]
    dsimp only [A, dummyAdversary, liftAdversary, Machine.id, ucState]
    uc_norm
  have hs2 :
      Machine.closeEval
          (((execMachine (fcoinWith unifBool).toProtocol A κ ({0} : Finset (Fin 2))).handle
              (.inl (1, .toss))).run
            (ucState unifBool A κ {0} a
              { corrupt0 := true, corrupt1 := false, started0 := true })) =
        unifBool.eval.map fun c =>
          (none, ucState unifBool A κ {0} a
            { corrupt0 := true, corrupt1 := false, started0 := true, started1 := true,
              coin := some c }) := by
    rw [execMachine_handle_inl_of_notMem _ _ _ _ (by decide), Machine.closeEval_map]
    dsimp only [IdealFunctionality.toProtocol, fcoinWith, fcoin, StateT.run, StateT.pure, ucState]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      Option.isNone_none, Bool.false_eq_true, Bool.true_and]
    uc_norm [PMF.bind_pure_comp]
  dsimp only [coinGuessGameWith, corrupt0GuessAttack, queryParty, queryAdv]
  rw [Machine.closeEval_bind, Machine.closeEval_sample, hinit, PMF.pure_bind,
    Machine.runFrom_query_bind_of_pure _ hs1, Machine.closeEval_runFrom_query_bind, hs2,
    PMF.bind_map, PMF.map_bind, ← PMF.bind_const unifBool.eval (PMF.pure true)]
  refine congrArg (PMF.bind unifBool.eval) (funext fun c => ?_)
  have hq0 :
      ((execMachine (fcoinWith unifBool).toProtocol A κ ({0} : Finset (Fin 2))).handle
          (.inr (.inr .query))).run
          (ucState unifBool A κ {0} a
            { corrupt0 := true, corrupt1 := false, started0 := true, started1 := true,
              coin := some c }) =
        pure (.inr (some ⟨true, true, some c⟩), ucState unifBool A κ {0} a
          { corrupt0 := true, corrupt1 := false, started0 := true, started1 := true,
            coin := some c }) := by
    rw [execMachine_handle_inr]
    dsimp only [A, dummyAdversary, liftAdversary, Machine.id, ucState]
    uc_norm
  rw [Function.comp_apply, Machine.runFrom_query_bind_of_pure _ hq0, Machine.runFrom_pure,
    Machine.closeEval_pure, PMF.pure_map]
  simp [ucState]

/-- `{1}`-corrupt non-dummy execution and post-delivery boundary: `probeAdv` with `sampleEnv`
recovers the fair coin (`succProbability = 1 / 2`), whereas `postDelivEnv` wins `coinGuessGame`
with probability `0` (`deliv0 = true`). -/
example (κ : ℕ) (z : List Bool) :
    (exec fcoin.toProtocol probeAdv {1} sampleEnv κ z).eval = unifBool.eval ∧
      Game.succProbability (exec fcoin.toProtocol probeAdv {1} sampleEnv κ z).eval = 1 / 2 ∧
      coinGuessGame probeAdv {1} z postDelivEnv κ = PMF.pure false := by
  have hfcoin : fcoinWith unifBool = fcoin := rfl
  have heval : (exec fcoin.toProtocol probeAdv {1} sampleEnv κ z).eval = unifBool.eval := by
    rw [← hfcoin, exec, Machine.eval_run_eq_bind_closeEval,
      eval_fcoinWith_init unifBool probeAdv κ {1} () rfl]
    simp only [show decide ((0 : Fin 2) ∈ ({1} : Finset (Fin 2))) = false by decide,
      show decide ((1 : Fin 2) ∈ ({1} : Finset (Fin 2))) = true by decide, PMF.pure_bind]
    dsimp only [sampleEnv]
    rw [eval_fcoinWith_probeAdv_runFrom unifBool κ _, PMF.map_comp]
    exact PMF.map_id _
  have hPost : coinGuessGame probeAdv {1} z postDelivEnv κ = PMF.pure false := by
    change coinGuessGameWith unifBool probeAdv {1} z postDelivEnv κ = PMF.pure false
    dsimp only [coinGuessGameWith, postDelivEnv, queryParty, queryAdv]
    have hinit := eval_fcoinWith_init unifBool probeAdv κ {1} () rfl
    simp only [show decide ((0 : Fin 2) ∈ ({1} : Finset (Fin 2))) = false by decide,
      show decide ((1 : Fin 2) ∈ ({1} : Finset (Fin 2))) = true by decide] at hinit
    rw [Machine.closeEval_bind, Machine.closeEval_sample, hinit, PMF.pure_bind,
      eval_fcoinWith_probeAdv_runFrom unifBool κ (fun _ => true), PMF.map_comp]
    dsimp only [Function.comp_def, ucState]
    simp only [Bool.not_true, Bool.and_false]
    exact PMF.map_const _ false
  refine ⟨heval, ?_, hPost⟩
  rw [Game.succProbability_eq_iff_apply_true_eq, heval, eval_unifBool_apply]
  norm_num

/-- Tightness at `1 / 2` and necessity of `(0 : Fin 2) ∉ C`: for every `b`, `coinGuessAttack b`
achieves exact `1 / 2` on honest `fcoin`, `{1}`-corrupt `probeAdv` also attains `≤ 1 / 2` (and in
fact `= 1 / 2` on a pre-delivery guess), while corrupting committer `0` lets `corrupt0GuessAttack`
succeed with probability `1 > 1 / 2`. -/
example (κ : ℕ) (z : List Bool) (b : Bool) :
    let preDelivProbeEnv :
        Environment 2 CoinTossInput CoinTossOutput (RoutedNetQ 2 CoinTossInput CoinTossBackdoor)
          (RoutedNetR CoinTossOutput (Option CoinTossStatus)) := fun _ _ => do
      let _ ← queryParty 0 .toss
      let _ ← queryAdv (.inl (1, .toss))
      pure b
    Game.succProbability
          (coinGuessGame (dummyAdversary 2 _ _) ∅ z (coinGuessAttack b) κ) = 1 / 2 ∧
      Game.succProbability (coinGuessGame probeAdv {1} z preDelivProbeEnv κ) ≤ 1 / 2 ∧
      (1 / 2 : ℝ≥0) <
        Game.succProbability (coinGuessGame (dummyAdversary 2 _ _) {0} z corrupt0GuessAttack κ) ∧
      Game.succProbability
          (coinGuessGame (dummyAdversary 2 _ _) {0} z corrupt0GuessAttack κ) = 1 := by
  intro preDelivProbeEnv
  refine ⟨succProbability_coinGuessAttack_eq_half b κ z,
    succProbability_coinGuessGame_le_half probeAdv (by decide) z preDelivProbeEnv κ,
    ?_, succProbability_corrupt0GuessAttack_eq_one κ z⟩
  rw [succProbability_corrupt0GuessAttack_eq_one]
  norm_num

/-- Biased-coin counterexample (`fcoinWith (pure b)`): replacing fair `unifBool` with a constant
coin lets `coinGuessAttack b` win with probability `1 > 1 / 2` before delivery. -/
example (b : Bool) (κ : ℕ) (z : List Bool) :
    Game.succProbability
        (coinGuessGameWith (pure b) (dummyAdversary 2 _ _) ∅ z (coinGuessAttack b) κ) = 1 ∧
      (1 / 2 : ℝ≥0) <
        Game.succProbability
          (coinGuessGameWith (pure b) (dummyAdversary 2 _ _) ∅ z (coinGuessAttack b) κ) := by
  let M := execMachine (fcoinWith (pure b)).toProtocol (dummyAdversary 2 _ _) κ ∅
  let s0 : CoinTossState := { corrupt0 := false, corrupt1 := false }
  let s1 : CoinTossState := { s0 with started0 := true }
  let s0M : M.State := ((), s0)
  let s1M : M.State := ((), s1)
  have hinit : M.init = pure s0M := by
    dsimp only [M, execMachine, Machine.comp, corruptRouter, fcoinWith, fcoin,
      IdealFunctionality.toProtocol, dummyAdversary, liftAdversary, s0M]
    simp only [Finset.notMem_empty, decide_false, pure_bind]; rfl
  have hs1 : (M.handle (.inl (0, .toss))).run s0M = pure (none, s1M) := by
    have hstep := execMachine_handle_inl_of_notMem (fcoinWith (pure b)).toProtocol
      (dummyAdversary 2 _ _) κ ∅ (i := (0 : Fin 2)) (Finset.notMem_empty _) .toss s0M
    rw [hstep]
    uc_norm [IdealFunctionality.toProtocol, fcoinWith, fcoin, StateT.run, s0M, s1M, s0, s1]
  have hs2 :
      (M.handle (.inl (1, .toss))).run s1M =
        pure (none, ((), { s1 with started1 := true, coin := some b })) := by
    have hstep := execMachine_handle_inl_of_notMem (fcoinWith (pure b)).toProtocol
      (dummyAdversary 2 _ _) κ ∅ (i := (1 : Fin 2)) (Finset.notMem_empty _) .toss s1M
    rw [hstep]
    dsimp only [IdealFunctionality.toProtocol, fcoinWith, fcoin, StateT.run, s1M, s0, s1]
    simp only [show (1 : Fin 2) ≠ 0 by decide, Option.isNone_none, ↓reduceIte,
      Bool.false_eq_true, Bool.true_and, pure_bind]
    rfl
  have hprob :
      Game.succProbability
          (coinGuessGameWith (pure b) (dummyAdversary 2 _ _) ∅ z (coinGuessAttack b) κ) = 1 := by
    rw [Game.succProbability_eq_one_iff]
    change (Machine.closeEval do
      let s ← ProbOracleComp.sample M.init
      M.runFrom (coinGuessAttack b κ z) s).map
      (fun ⟨g, _, sF⟩ => match sF.coin with
        | some c => decide (g = c && !sF.deliv0)
        | none => false) = PMF.pure true
    dsimp only [coinGuessAttack]
    rw [Machine.closeEval_bind, hinit, Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_bind,
      Machine.runFrom_query_bind_of_pure M hs1, Machine.runFrom_query_bind_of_pure M hs2,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp [s1, s0]
  exact ⟨hprob, by rw [hprob]; norm_num⟩

end CslibFrontierTests.Crypto.UCCoinTossingConcrete

end ConcreteCoinTossing

/-!
## Concrete composition and end-to-end bounds for `CoinTossing/Concrete`

Exercises `CoinTossing/Concrete.lean` (`coinToss_compose_dummy_advantage_eq`,
`coinToss_roCommit_dummy_indistinguishableWithin`, `coinToss_roCommit_indistinguishableWithin`,
`coinToss_crsCommit_dummy_advantage_le`, `coinToss_crsCommit_advantage_le`, and
`coinToss_crsCommit_corrupt_indistinguishableWithin`) on concrete numerical security parameters
and boundary regimes (`< 1` vs `≥ 1`), with `0` new public exports.
-/

section ConcreteComposedCoinTossing

namespace CslibFrontierTests.Crypto.UCCoinTossingComposedConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

private def saltBits128 : ℕ → ℕ := fun _ => 128

private def outBits256 : ℕ → ℕ := fun _ => 256

private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by decide, by decide, by decide, by decide, by decide⟩

-- 1. End-to-end `ROCommitment -> CoinTossing`: `128`-bit salt / `256`-bit RO gives `< 1` concrete
-- error at `q = 2 ^ 30` (dummy adversary) and at `qA = 1, qZ = 2 ^ 29` (general adversary).
example :
    Game.IndistinguishableWithin
      (ucDummyGame (compose coinTossHybrid (roCommitProtocol saltBits128 outBits256)))
      (ucGame fcoin.toProtocol (coinTossComposedDummySim (roCommitSim saltBits128 outBits256)))
      (fun κ qZ test => ucWithinCalls κ qZ test ∧ qZ ≤ 2 ^ 30)
      (fun _ _ => 1 / (2 : ℝ≥0) ^ 95) ∧
    (1 / (2 : ℝ≥0) ^ 95 : ℝ≥0) < 1 := by
  refine ⟨?_, by rw [← NNReal.coe_lt_coe]; push_cast; norm_num⟩
  have h := coinToss_roCommit_dummy_indistinguishableWithin saltBits128 outBits256
    (fun κ qZ test => ucWithinCalls κ qZ test ∧ qZ ≤ 2 ^ 30) (fun _ qZ => qZ)
    (fun _ _ _ hw => hw.1)
  refine fun κ qZ test hw => (h κ qZ test hw).trans ?_
  unfold roCommitConcreteDummyError saltBits128 outBits256
  have hb : ucAbsorbBound qZ 3 ≤ 5 * 2 ^ 30 + 4 := by unfold ucAbsorbBound; omega
  refine max_le ?_ ?_
  · refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hb 1))
      (by positivity)).trans ?_
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  · refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose 2 hb))
      (by positivity)).trans ?_
    rw [← NNReal.coe_le_coe]; push_cast; norm_num [Nat.choose_two_right]

example {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput
      (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (CoinTossNetR ⊕ RoutedNetR CommitmentOutput ROCommitFullNetR) AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded 1) :
    Game.IndistinguishableWithin
      (ucGame (compose coinTossHybrid (roCommitProtocol saltBits128 outBits256)) A)
      (ucGame fcoin.toProtocol
        (compSim (coinTossComposedDummySim (roCommitSim saltBits128 outBits256)) A))
      (fun κ qZ test => ucWithinCalls κ qZ test ∧ qZ ≤ 2 ^ 29)
      (fun _ _ => 1 / (2 : ℝ≥0) ^ 94) ∧
    (1 / (2 : ℝ≥0) ^ 94 : ℝ≥0) < 1 := by
  refine ⟨?_, by rw [← NNReal.coe_lt_coe]; push_cast; norm_num⟩
  have h := coinToss_roCommit_indistinguishableWithin saltBits128 outBits256 A (fun _ => 1) hA
    (fun κ qZ test => ucWithinCalls κ qZ test ∧ qZ ≤ 2 ^ 29) (fun _ qZ => qZ)
    (fun _ _ _ hw => hw.1)
  refine fun κ qZ test hw => (h κ qZ test hw).trans ?_
  unfold roCommitConcreteDummyError saltBits128 outBits256
  have hb : ucAbsorbBound (ucAbsorbBound qZ 1) 3 ≤ 15 * 2 ^ 29 + 14 := by
    unfold ucAbsorbBound; omega
  refine max_le ?_ ?_
  · refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hb 1))
      (by positivity)).trans ?_
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  · refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose 2 hb))
      (by positivity)).trans ?_
    rw [← NNReal.coe_le_coe]; push_cast; norm_num [Nat.choose_two_right]

-- 2. Parameter-regime boundary on `roCommitConcreteDummyError _ _ _ (ucAbsorbBound 2 3)`:
-- `outBits = 8` keeps the error strictly below `1`, while `outBits = 6` exceeds `1`.
example (κ : ℕ) :
    roCommitConcreteDummyError (fun _ => 6) (fun _ => 8) κ (ucAbsorbBound 2 3) = 91 / 256 ∧
    roCommitConcreteDummyError (fun _ => 6) (fun _ => 8) κ (ucAbsorbBound 2 3) < 1 ∧
    (1 : ℝ≥0) < roCommitConcreteDummyError (fun _ => 6) (fun _ => 6) κ (ucAbsorbBound 2 3) := by
  unfold roCommitConcreteDummyError ucAbsorbBound
  rw [← NNReal.coe_inj, ← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
  push_cast
  norm_num [Nat.choose_two_right]

-- 3. End-to-end `CRSCommitment -> CoinTossing` on `d23` (`order = 11`): `C = {0, 1}` exact `0`,
-- `C = {0}` boundary (`< 1` at `κ = 1` vs `> 1` at `κ = 0`), and `dummy` / general `draw` bounds.
example {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput
      (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (CoinTossNetR ⊕ RoutedNetR CommitmentOutput CRSCommitFullNetR) AdvQ AdvR)
    (Z : Environment 2 CoinTossInput CoinTossOutput AdvQ AdvR)
    (draw : Computational.Sampler) :
    Game.IndistinguishableWithin
      (ucGame (compose coinTossHybrid (crsCommitProtocol schnorrGroups (fun _ => d23))) A)
      (ucGame fcoin.toProtocol
        (compSim (coinTossComposedDummySim (crsCommitSim schnorrGroups (fun _ => d23))) A))
      (fun _ (_ : Unit) test => test.corrupted = {0, 1}) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (ucGame (compose coinTossHybrid (crsCommitProtocol schnorrGroups (fun _ => d23))) A)
      (ucGame fcoin.toProtocol
        (compSim (coinTossComposedDummySim (crsCommitSim schnorrGroups (fun _ => d23))) A))
      (fun _ (_ : Unit) test => test.corrupted = {0})
      (fun κ _ => (11 : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) ∧
    ((11 : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ 1 < 1) ∧
    ((1 : ℝ≥0) < (11 : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ 0) ∧
    Game.advantage
      (Computational.sampled
        (exec (compose coinTossHybrid (crsCommitProtocol schnorrGroups (fun _ => d23))) A {0} Z)
        draw 1)
      (Computational.sampled
        (exec fcoin.toProtocol
          (compSim (coinTossComposedDummySim (crsCommitSim schnorrGroups (fun _ => d23))) A) {0} Z)
        draw 1) ≤ (11 : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ 1 := by
  have h01 := coinToss_crsCommit_corrupt_indistinguishableWithin schnorrGroups (fun _ => d23) A
    {0, 1} (by decide) (fun _ (_ : Unit) test => test.corrupted = {0, 1}) (fun _ _ _ h => h)
  have h0 := coinToss_crsCommit_corrupt_indistinguishableWithin schnorrGroups (fun _ => d23) A
    {0} (by decide) (fun _ (_ : Unit) test => test.corrupted = {0}) (fun _ _ _ h => h)
  have hgen := coinToss_crsCommit_advantage_le schnorrGroups (fun _ => d23) A {0} Z draw 1
  simp only [show (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) by decide,
    show (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) by decide,
    show (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) by decide, ↓reduceIte] at h01 h0 hgen
  refine ⟨h01, h0, ?_, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe]; push_cast; norm_num
  · rw [← NNReal.coe_lt_coe]; push_cast; norm_num
  · simpa [schnorrGroups, d23] using hgen

-- 4. Pointwise advantage equality and dummy-adversary `d23` bound on a concrete `draw`.
example (Z : Environment 2 CoinTossInput CoinTossOutput
      (RoutedNetQ 2 CoinTossInput (CoinTossNetQ ⊕ RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ))
      (RoutedNetR CoinTossOutput (CoinTossNetR ⊕ RoutedNetR CommitmentOutput CRSCommitFullNetR)))
    (κ : ℕ) :
    advantage (compose coinTossHybrid (crsCommitProtocol schnorrGroups (fun _ => d23)))
      fcoin.toProtocol (dummyAdversary 2 _ _)
      (coinTossComposedDummySim (crsCommitSim schnorrGroups (fun _ => d23))) {0} Z κ [] =
      advantage (crsCommitProtocol schnorrGroups (fun _ => d23)) fcom.toProtocol
        (dummyAdversary 2 _ _) (crsCommitSim schnorrGroups (fun _ => d23)) {0}
        (absorbHybrid {0} coinTossHybrid Z) κ [] ∧
    Game.advantage
      (Computational.sampled
        (exec (compose coinTossHybrid (crsCommitProtocol schnorrGroups (fun _ => d23)))
          (dummyAdversary 2 _ _) {0} Z) (fun n => (ProbComp.unifFin n).map fun x => [x.val = 0]) 2)
      (Computational.sampled
        (exec fcoin.toProtocol
          (coinTossComposedDummySim (crsCommitSim schnorrGroups (fun _ => d23))) {0} Z)
        (fun n => (ProbComp.unifFin n).map fun x => [x.val = 0]) 2) ≤
      (11 : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ 2 := by
  have heq := coinToss_compose_dummy_advantage_eq (crsCommitProtocol schnorrGroups (fun _ => d23))
    (crsCommitSim schnorrGroups (fun _ => d23)) {0} Z κ []
  have hle := coinToss_crsCommit_dummy_advantage_le schnorrGroups (fun _ => d23) {0} Z
    (fun n => (ProbComp.unifFin n).map fun x => [x.val = 0]) 2
  simp only [show (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) by decide,
    show (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) by decide, ↓reduceIte] at hle
  exact ⟨heq, by simpa [schnorrGroups, d23] using hle⟩

end CslibFrontierTests.Crypto.UCCoinTossingComposedConcrete

end ConcreteComposedCoinTossing

section CoinTossingExecCutTests

namespace CslibFrontierTests.Crypto.UCCoinTossingExecCut

open Cslib Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM Cslib.ForMathlib

private noncomputable def ctScalingDraw : ℕ → ProbComp (List Bool) :=
  BitString.sampleList

private theorem ctScalingDraw_isPPT : IsPPTOn encUnary encBits ctScalingDraw :=
  isPPTOn_sampleList

private abbrev CtRealAdvQ := RoutedNetQ 2 CoinTossInput CoinTossFullNetQ
private abbrev CtRealAdvR := RoutedNetR CoinTossOutput CoinTossFullNetR

private def ctProbeStep (_ : Unit) :
    ProbOracleComp (execSpec 2 CoinTossInput CoinTossOutput CtRealAdvQ CtRealAdvR) Unit := do
  let _ ← queryAdv (In := CoinTossInput) (Out := CoinTossOutput) (.inr (.inl .readBit))
  pure ()

private def ctScalingEnv :
    Environment 2 CoinTossInput CoinTossOutput CtRealAdvQ CtRealAdvR :=
  fun _ z => do
    let _ ← queryParty (Out := CoinTossOutput) (AdvQ := CtRealAdvQ) (AdvR := CtRealAdvR) 0 .toss
    let _ ← queryParty (Out := CoinTossOutput) (AdvQ := CtRealAdvQ) (AdvR := CtRealAdvR) 1 .toss
    let _ ← OracleComp.iterate z.length ctProbeStep ()
    let out ← queryParty (Out := CoinTossOutput) (AdvQ := CtRealAdvQ) (AdvR := CtRealAdvR) 0 .query
    return decide (out = some (.coin true)) != z.headD false

private theorem lowerWith_iterate_ctProbe (limit n : ℕ) :
    ProbOracleComp.lowerWith (WordInterface.exec coinTossPartyPort coinTossRealNetPort) limit
      (OracleComp.iterate n ctProbeStep ()) =
      OracleComp.iterate n (fun _ => (fun _ => ()) <$> (List.take limit <$> ProbOracleComp.query
        (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool)
        ((Sum.inr () : Unit ⊕ Unit),
          (WordInterface.exec coinTossPartyPort coinTossRealNetPort).request
            (.inr (.inr (.inl .readBit)))))) () := by
  induction n with
  | zero =>
    rw [OracleComp.iterate_zero, ProbOracleComp.lowerWith_pure]
    rfl
  | succ n ih =>
    rw [OracleComp.iterate_succ, OracleComp.iterate_succ, ProbOracleComp.lowerWith_bind, ih]
    congr 1

private theorem ctProbeStep_isPPT :
    IsOraclePPTOn (Operation := Unit ⊕ Unit) (encProd encEnvParam encUnit) encUnit
      (fun pair => (fun _ => ()) <$> (List.take pair.1.replyBound <$> ProbOracleComp.query
        (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool)
        ((Sum.inr () : Unit ⊕ Unit),
          (WordInterface.exec coinTossPartyPort coinTossRealNetPort).request
            (.inr (.inr (.inl .readBit)))))) := by
  let rq := (WordInterface.exec coinTossPartyPort coinTossRealNetPort).request
    (.inr (.inr (.inl .readBit)))
  have hq : IsOraclePPTOn (Operation := Unit ⊕ Unit) (encProd encEnvParam encUnit) encBits
      (fun pair : EnvParam × Unit => List.take pair.1.replyBound <$> ProbOracleComp.query
        (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool)
        ((Sum.inr () : Unit ⊕ Unit), rq)) :=
    IsOraclePPTOn.query_take_with (opEncoding := encFinite (Unit ⊕ Unit))
      (ComputableInPolyTime.const (encOut := encFinite (Unit ⊕ Unit)) (Sum.inr () : Unit ⊕ Unit))
      (ComputableInPolyTime.const rq) (by realize_ppt)
  exact hq.map (ComputableInPolyTime.const ())

private theorem ctScalingEnv_isPPT :
    ctScalingEnv.IsPPT coinTossPartyPort coinTossRealNetPort := by
  let iE := WordInterface.exec coinTossPartyPort coinTossRealNetPort
  have hQ0 : IsOraclePPTOn encEnvParam encBits fun e : EnvParam =>
      iE.reply (.inl (0, .toss)) <$> iE.lowerQuery e.replyBound (.inl (0, .toss)) :=
    iE.isOraclePPTOn_lowerWith_query (ComputableInPolyTime.const _)
      (ComputableInPolyTime.const _) (by realize_ppt)
  have hQ1 : IsOraclePPTOn (encProd encEnvParam encBits) encBits fun p : EnvParam × List Bool =>
      iE.reply (.inl (1, .toss)) <$> iE.lowerQuery p.1.replyBound (.inl (1, .toss)) :=
    iE.isOraclePPTOn_lowerWith_query (ComputableInPolyTime.const _)
      (ComputableInPolyTime.const _) (by realize_ppt)
  have hLoop := ((IsOraclePPTOn.iterateWith_spec (initial := fun _ : EnvParam => ())
    (count := fun e : EnvParam => e.aux.length)
    (step := fun e _ => (fun _ => ()) <$> (List.take e.replyBound <$>
      ProbOracleComp.query (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool)
        ((Sum.inr () : Unit ⊕ Unit), iE.request (.inr (.inr (.inl .readBit))))))
    (by realize_ppt) (ComputableInPolyTime.const ()) ctProbeStep_isPPT
    (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (size := fun _ => (encUnit ()).length) (PolyBounded.const _)
    (fun _ _ _ _ _ => le_rfl)).1.preprocess
      ((ComputableInPolyTime.fst encEnvParam encBits).comp
        (ComputableInPolyTime.fst (encProd encEnvParam encBits) encBits)))
  have _ : Finite CoinTossOutput := finite_coinTossOutput
  have hQ0q : IsOraclePPTOn (encProd (encProd (encProd encEnvParam encBits) encBits) encUnit)
      (encFinite (Option CoinTossOutput))
      fun p : ((EnvParam × List Bool) × List Bool) × Unit =>
        iE.lowerQuery p.1.1.1.replyBound (.inl (0, .query)) := by
    refine ((iE.isOraclePPTOn_lowerWith_query
      (input := encProd (encProd (encProd encEnvParam encBits) encBits) encUnit)
      (query := fun _ => .inl (0, .query)) (limit := fun p => p.1.1.1.replyBound)
      (ComputableInPolyTime.const _) (ComputableInPolyTime.const _) (by realize_ppt)).map
      ((ComputableInPolyTime.of_finite (id : Option CoinTossOutput → Option CoinTossOutput)
        (encIn := coinTossPartyPort.reply) (encOut := encFinite (Option CoinTossOutput))).comp
        coinTossPartyPort.replyDecoder.computableInPolyTime)).congr fun _ _ _ _ => ?_
    dsimp only [Function.comp_def, id_eq]
    rw [Functor.map_map,
      show (fun a => coinTossPartyPort.replyDecoder.decode ((iE.reply (.inl (0, .query))) a)) =
        id from funext fun x => coinTossPartyPort.replyDecoder.decode_enc x, id_map]
    dsimp only [ProbOracleComp.lowerWith]
    rw [ProbOracleComp.simulate_query]
  have hprog : IsOraclePPTOn encEnvParam encBool (fun e : EnvParam => do
      let _ ← iE.reply (.inl (0, .toss)) <$> iE.lowerQuery e.replyBound (.inl (0, .toss))
      let _ ← iE.reply (.inl (1, .toss)) <$> iE.lowerQuery e.replyBound (.inl (1, .toss))
      let _ ← OracleComp.iterate e.aux.length
        (fun _ => (fun _ => ()) <$> (List.take e.replyBound <$>
          ProbOracleComp.query (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool)
            ((Sum.inr () : Unit ⊕ Unit), iE.request (.inr (.inr (.inl .readBit)))))) ()
      let out ← iE.lowerQuery e.replyBound (.inl (0, .query))
      pure (decide (out = some (.coin true)) != e.aux.headD false)) :=
    hQ0.bind_with (hQ1.bind_with (hLoop.bind_with
      (hQ0q.map_with (f := fun p out => decide (out = some (.coin true)) != p.1.1.1.aux.headD false)
        (by realize_ppt))))
  refine hprog.congr fun e _ _ _ => ?_
  simp only [ctScalingEnv, queryParty, ProbOracleComp.lowerWith_bind,
    ProbOracleComp.lowerWith_pure, lowerWith_iterate_ctProbe, iE]
  rfl

private theorem ge_of_isQueryBounded_iterate_ctProbe_bind (n M : ℕ)
    (k : Unit → ProbOracleComp (execSpec 2 CoinTossInput CoinTossOutput CtRealAdvQ CtRealAdvR) Bool)
    (h : OracleComp.IsQueryBounded (OracleComp.iterate n ctProbeStep () >>= k) M) : n ≤ M := by
  induction n generalizing M with
  | zero => exact Nat.zero_le M
  | succ n ih =>
    rw [OracleComp.iterate_succ_bind] at h
    simp only [ctProbeStep, queryAdv, bind_assoc, pure_bind] at h
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    change 1 ≤ M at hle
    have hrest := ih (M - 1) (by
      simpa only [PFunctor.FreeM.bind_eq_bind, pure_bind] using hcont default)
    omega

/-- Non-vacuity: `ctScalingEnv` requires queries growing at least linearly with `z.length`, so no
constant query bound covers `ctScalingEnv κ z`. -/
theorem ctScalingEnv_not_constQueryBounded :
    ¬ ∃ K : ℕ, ∀ κ z, OracleComp.IsQueryBounded (ctScalingEnv κ z) K := by
  rintro ⟨K, hK⟩
  have hz := hK 0 (List.replicate (K + 1) false)
  dsimp only [ctScalingEnv, queryParty] at hz
  obtain ⟨_, hc1⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hz
  obtain ⟨_, hc2⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (hc1 none)
  have hc2' : OracleComp.IsQueryBounded
      (OracleComp.iterate (List.replicate (K + 1) false).length ctProbeStep () >>= fun _ =>
        ProbOracleComp.query (.inl (0, .query)) >>= fun out =>
          pure (decide (out = some (.coin true)) !=
            (List.replicate (K + 1) false).headD false)) (K - 1 - 1) := by
    simpa only [PFunctor.FreeM.bind_eq_bind, pure_bind] using hc2 none
  rw [List.length_replicate] at hc2'
  have hge := ge_of_isQueryBounded_iterate_ctProbe_bind (K + 1) (K - 1 - 1) _ hc2'
  omega

/-- Exercise profile eligibility, dummy test admission, unconditional `ProtocolCap`, `fcoin_isPPT`,
and global reply bounds on `ctScalingEnv` for every `C : Finset (Fin 2)`. -/
theorem coinTossing_execCut_scaling_caps (C : Finset (Fin 2)) :
    (coinTossExecCutSource coinTossRealNetPort).Eligible coinTossRealNetPort
      (dummyAdversary 2 _ _) ∧
    (coinTossExecCutSource coinTossRealNetPort).Tests coinTossPartyPort coinTossRealNetPort
      (dummyAdversary 2 _ _) C ctScalingEnv ∧
    Computational.ProtocolCap coinTossPartyPort coinTossProtocolNetPort coinTossProtocol
      (dummyAdversary 2 _ _) C ctScalingEnv ∧
    Computational.ProtocolCap coinTossPartyPort coinTossBackPort fcoin.toProtocol
      coinTossSim C ctScalingEnv ∧
    fcoin.IsPPT coinTossPartyPort coinTossBackPort ∧
    Machine.IsReplyBounded coinTossProtocol WordInterface.empty
      (WordInterface.protocol coinTossPartyPort coinTossProtocolNetPort) ∧
    Machine.IsReplyBounded fcoin.toProtocol WordInterface.empty
      (WordInterface.protocol coinTossPartyPort coinTossBackPort) :=
  ⟨coinTossExecCutSource_eligible_dummy,
    coinTossExecCutSource_tests_dummy C ctScalingEnv_isPPT,
    protocolCap_coinTossProtocol _ C _,
    protocolCap_fcoin _ C _,
    fcoin_isPPT,
    coinTossProtocol_isReplyBounded,
    fcoin_isReplyBounded⟩

/-- Exercise finite-control `ExecCap` theorems across arbitrary finite-reply control ports
`[Finite RF] (ctlFin : WordPort QF RF)` and static corruption sets `C : Finset (Fin 2)`. -/
theorem coinTossing_execCut_finiteControl_caps {QF RF : Type} [Finite RF]
    (ctlFin : WordPort QF RF) (C : Finset (Fin 2))
    (AFin : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR QF RF)
    (SFin : ExecAdversary 2 CoinTossInput CoinTossOutput
      CoinTossBackdoor (Option CoinTossStatus) QF RF)
    (ZFin : Environment 2 CoinTossInput CoinTossOutput QF RF) :
    Computational.ExecCap coinTossPartyPort coinTossProtocolNetPort ctlFin
      coinTossProtocol AFin C ZFin ∧
    Computational.ExecCap coinTossPartyPort coinTossBackPort ctlFin
      fcoin.toProtocol SFin C ZFin :=
  ⟨execCap_coinTossProtocol_of_finiteControl ctlFin AFin C ZFin,
    execCap_fcoin_of_finiteControl ctlFin SFin C ZFin⟩

/-- Exercise general `ExecCut` dummy/adversary witnesses, concrete witnesses, and closed
strict-PPT execution output laws across arbitrary `(ctl, A, C, Z)`. -/
theorem coinTossing_execCut_witness_variants {Q R : Type} (ctl : WordPort Q R)
    (C : Finset (Fin 2))
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R)
    (Z : Environment 2 CoinTossInput CoinTossOutput Q R)
    (hA : (coinTossExecCutSource ctl).Eligible ctl A)
    (hZ : (coinTossExecCutSource ctl).Tests coinTossPartyPort ctl A C Z) :
    Computational.Witness coinTossPartyPort coinTossRealNetPort
      (coinTossExecCutSource coinTossRealNetPort) (coinTossExecCutTarget coinTossRealNetPort)
      coinTossProtocol fcoin.toProtocol (dummyAdversary 2 _ _) coinTossSim ∧
    Computational.Witness coinTossPartyPort ctl
      (coinTossExecCutSource ctl) (coinTossExecCutTarget ctl)
      coinTossProtocol fcoin.toProtocol A (compSim coinTossSim A) ∧
    Computational.ConcreteWitness (coinTossExecCutRuntimeSource ctl)
      (coinTossExecCutRuntimeTarget ctl) coinTossProtocol fcoin.toProtocol
      A (compSim coinTossSim A) (fun _ b => b) (fun _ _ => 0) ∧
    IsPPT encBool (fun κ z => exec fcoin.toProtocol (compSim coinTossSim A) C Z κ z) ∧
    IsPPT encBool (fun κ z => exec coinTossProtocol A C Z κ z) :=
  ⟨coinToss_execCut_dummy_witness,
    coinToss_execCut_witness ctl hA,
    coinToss_execCut_concreteWitness ctl hA,
    isPPT_ideal_exec_coinToss_execCut ctl hA C hZ,
    isPPT_real_exec_coinToss_execCut ctl hA C hZ⟩

/-- Exercise `ExecCut` emulation, `BoundedEmulation`, concrete `RuntimeBudget` emulation,
and closed strict-PPT execution laws on `(ctScalingDraw, ctScalingEnv)` for every static
corruption set `C : Finset (Fin 2)`. -/
theorem coinTossing_execCut_scaling_emulation (C : Finset (Fin 2)) :
    IsPPT encBool (fun κ z =>
      exec fcoin.toProtocol (compSim coinTossSim (dummyAdversary 2 _ _)) C ctScalingEnv κ z) ∧
    IsPPT encBool (fun κ z =>
      exec coinTossProtocol (dummyAdversary 2 _ _) C ctScalingEnv κ z) ∧
    Computational.EmulatesOn coinTossPartyPort coinTossRealNetPort
      (coinTossExecCutSource coinTossRealNetPort) (coinTossExecCutTarget coinTossRealNetPort)
      coinTossProtocol fcoin.toProtocol ∧
    Computational.ConcreteEmulates (coinTossExecCutRuntimeSource coinTossRealNetPort)
      (coinTossExecCutRuntimeTarget coinTossRealNetPort) coinTossProtocol fcoin.toProtocol
      (fun _ b => b) (fun _ _ => 0) ∧
    (∃ S, Computational.Witness coinTossPartyPort coinTossRealNetPort
        (Computational.Profile.execCut coinTossPartyPort coinTossProtocolNetPort
          coinTossRealNetPort coinTossProtocol)
        (coinTossExecCutTarget coinTossRealNetPort) coinTossProtocol fcoin.toProtocol
        (dummyAdversary 2 _ _) S ∧
      IsPPT encBool (fun κ z =>
        exec coinTossProtocol (dummyAdversary 2 _ _) C ctScalingEnv κ z) ∧
      IsPPT encBool (fun κ z => exec fcoin.toProtocol S C ctScalingEnv κ z)) ∧
    (∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      ∀ κ, (coinTossExecCutRuntimeSource coinTossRealNetPort).tester
        κ (budget κ) (dummyAdversary 2 _ _) C ctScalingEnv ctScalingDraw ∧
      (coinTossExecCutRuntimeTarget coinTossRealNetPort).tester
        κ (budget κ) coinTossSim C ctScalingEnv ctScalingDraw ∧
      (coinTossExecCutRuntimeTarget coinTossRealNetPort).tester
        κ (budget κ) (compSim coinTossSim (dummyAdversary 2 _ _)) C
        ctScalingEnv ctScalingDraw) := by
  have hElig := coinTossExecCutSource_eligible_dummy
  have hTests := coinTossExecCutSource_tests_dummy C ctScalingEnv_isPPT
  obtain ⟨S, hW, hPPT⟩ := (coinToss_boundedEmulation coinTossRealNetPort).exists_efficient_exec
    (dummyAdversary 2 _ _) hElig.1
  obtain ⟨budget, hpoly, _, hWithin⟩ := Computational.exists_polyRuntimeSchedule ctScalingEnv_isPPT
    ctScalingDraw_isPPT (fun _ => 0) (by fun_prop)
  exact ⟨isPPT_ideal_exec_coinToss_execCut coinTossRealNetPort hElig C hTests,
    isPPT_real_exec_coinToss_execCut coinTossRealNetPort hElig C hTests,
    coinToss_execCut_emulatesOn coinTossRealNetPort,
    coinToss_execCut_concreteEmulates coinTossRealNetPort,
    ⟨S, hW, hPPT C ctScalingEnv
      ⟨ctScalingEnv_isPPT, hTests.2.2, protocolCap_coinTossProtocol _ C _⟩⟩,
    budget, hpoly, fun κ => ⟨⟨⟨trivial, hTests.2.2⟩, Nat.zero_le _, hWithin κ⟩,
      ⟨(coinToss_execCut_dummy_witness.carry C ctScalingEnv hTests).2,
        Nat.zero_le _, hWithin κ⟩,
      ⟨((coinToss_execCut_witness coinTossRealNetPort hElig).carry C ctScalingEnv hTests).2,
        Nat.zero_le _, hWithin κ⟩⟩⟩

/-! ### `#10521` echo-doubling separation: uncapped `coinTossTarget` accepts, `execCut` rejects -/

private def ctBitsPort : WordPort (List Bool) (List Bool) :=
  WordPort.ofDecoder Decoder.bits Decoder.bits

private def ctDoublingAdv :
    ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR
      (List Bool) (List Bool) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun w () => pure (w ++ w, ()) }

private theorem ctDoublingAdv_isPPT :
    ctDoublingAdv.IsPPT coinTossRealNetPort ctBitsPort := by
  let iE := WordInterface.net ctBitsPort
  have hHandle : IsOraclePPTOn (Operation := (WordInterface.net coinTossRealNetPort).Channel)
      (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits) (encProd encBits encBits)
      (fun x => wordHandle (fun κ C => ctDoublingAdv κ C)
        (WordInterface.net coinTossRealNetPort) iE (fun _ _ => punitWordCodec)
        x.1 x.2.1 x.2.2) := by
    have hdet : ComputableInPolyTime
        (fun x : PPTParam 2 × (iE.Channel × List Bool) × List Bool =>
          let w := ctBitsPort.queryDecoder.decode x.2.1.2
          (w ++ w, ([] : List Bool)))
        (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits)
        (encProd encBits encBits) := by
      have _ := ctBitsPort.queryDecoder.computableInPolyTime
      realize_ppt
    refine hdet.isPPTOn.isOraclePPTOn.congr fun x _ _ _ => ?_
    dsimp only [wordHandle, ctDoublingAdv, StateT.run]
    rw [ProbOracleComp.runWith_sample, ProbComp.eval_pure, PMF.pure_map,
      ProbOracleComp.lowerWith_pure, map_pure, ProbOracleComp.runWith_pure]
    dsimp only
    have hrep : iE.reply (iE.decodeQuery x.2.1.1 x.2.1.2)
        (iE.decodeQuery x.2.1.1 x.2.1.2 ++ iE.decodeQuery x.2.1.1 x.2.1.2) =
        iE.decodeQuery x.2.1.1 x.2.1.2 ++ iE.decodeQuery x.2.1.1 x.2.1.2 :=
      encBits_apply _
    have hdec : iE.decodeQuery x.2.1.1 x.2.1.2 = ctBitsPort.queryDecoder.decode x.2.1.2 := rfl
    have hcod : punitWordCodec.enc () = ([] : List Bool) := rfl
    rw [hrep, hdec, hcod]
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := by
      have hconst : IsPPTOn (encPPTParam 2) encBits fun _ : PPTParam 2 => pure ([] : List Bool) :=
        by realize_ppt
      refine hconst.congr fun _ => ?_
      dsimp only [ctDoublingAdv, punitWordCodec]
      rw [map_pure]
      rfl
    handle := hHandle
    normalize := by realize_ppt [punitWordCodec]
    growth := fun _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ result hmem => by
      dsimp only [wordHandle, ctDoublingAdv, StateT.run] at hmem
      rw [ProbOracleComp.lowerWith_pure, map_pure] at hmem
      have hEq : result = (_, punitWordCodec.enc ()) := Set.mem_singleton_iff.mp hmem
      rw [hEq]
      exact Nat.zero_le _ }⟩

private def ctFeedbackStep (w : List Bool) :
    ProbOracleComp (execSpec 2 CoinTossInput CoinTossOutput (List Bool) (List Bool)) (List Bool) :=
  queryAdv (In := CoinTossInput) (Out := CoinTossOutput) w

private def ctFeedbackEnv :
    Environment 2 CoinTossInput CoinTossOutput (List Bool) (List Bool) :=
  fun κ _ => (fun _ => true) <$> OracleComp.iterate (κ + 1) ctFeedbackStep [true]

private theorem ctFeedbackEnv_isPPT :
    ctFeedbackEnv.IsPPT coinTossPartyPort ctBitsPort := by
  let iE := WordInterface.exec coinTossPartyPort ctBitsPort
  have hreq : ComputableInPolyTime
      (fun pair : EnvParam × List Bool => iE.request (.inr pair.2))
      (encProd encEnvParam encBits) encBits := by
    rw [show (fun pair : EnvParam × List Bool => iE.request (.inr pair.2)) = Prod.snd from
      funext fun pair => encBits_apply pair.2]
    realize_ppt
  have hStep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun pair : EnvParam × List Bool =>
        List.take pair.1.replyBound <$> ProbOracleComp.query
          (spec := fun _ : iE.Channel × List Bool => List Bool)
          (iE.channel (.inr pair.2), iE.request (.inr pair.2))) :=
    IsOraclePPTOn.query_take_with (opEncoding := encFinite iE.Channel)
      (ComputableInPolyTime.const (iE.channel (.inr []))) hreq (by realize_ppt)
  have hSize : PolyBounded (fun e : EnvParam => (encEnvParam e).length)
      (fun e => 1 + e.replyBound) :=
    ((PolyBounded.const 1).add PolyBounded.self).mono fun e => by
      have : e.replyBound ≤ (encEnvParam e).length := by enc_len [encEnvParam_apply]
      omega
  have hIter : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBits
      (fun e : EnvParam => OracleComp.iterate (e.secParam + 1)
        (fun w : List Bool => List.take e.replyBound <$> ProbOracleComp.query
          (spec := fun _ : iE.Channel × List Bool => List Bool)
          (iE.channel (.inr w), iE.request (.inr w))) [true]) := by
    refine (IsOraclePPTOn.iterateWith_spec (initial := fun _ : EnvParam => [true])
      (count := fun e : EnvParam => e.secParam + 1) (by realize_ppt)
      (ComputableInPolyTime.const [true]) hStep
      (fun e _ w => w.length ≤ 1 + e.replyBound)
      (fun _ => by simp) (fun e _ _ _ w hw hmem => ?_)
      (size := fun e => 1 + e.replyBound) hSize
      (fun e _ w _ h => by simpa [encBits_apply] using h)).1
    rw [OracleComp.mem_supportWith_map_iff] at hmem
    obtain ⟨w', -, rfl⟩ := hmem
    exact (List.length_take_le _ _).trans (Nat.le_add_left _ _)
  have hDrop : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBool fun e : EnvParam =>
      (fun _ => true) <$> OracleComp.iterate (e.secParam + 1)
        (fun w : List Bool => List.take e.replyBound <$> ProbOracleComp.query
          (spec := fun _ : iE.Channel × List Bool => List Bool)
          (iE.channel (.inr w), iE.request (.inr w))) [true] :=
    hIter.map (ComputableInPolyTime.const true)
  refine hDrop.congr fun e _ _ _ => ?_
  have hlo : ∀ k w,
      ProbOracleComp.lowerWith iE e.replyBound (OracleComp.iterate k ctFeedbackStep w) =
      OracleComp.iterate k (fun u => List.take e.replyBound <$> ProbOracleComp.query
        (spec := fun _ : iE.Channel × List Bool => List Bool)
        (iE.channel (.inr u), iE.request (.inr u))) w := by
    intro k
    induction k with
    | zero =>
      intro w
      rw [OracleComp.iterate_zero, OracleComp.iterate_zero, ProbOracleComp.lowerWith_pure]
    | succ k ih =>
      intro w
      rw [OracleComp.iterate_succ, OracleComp.iterate_succ, ProbOracleComp.lowerWith_bind, ih]
      congr 1
  simp [ctFeedbackEnv, ProbOracleComp.lowerWith_map, hlo, iE]

private theorem ct_two_pow_mul_le_of_repliesFitOn
    {ιI : Type} {I : ιI → Type} {iI : WordInterface I}
    {m : Machine I (execSpec 2 CoinTossInput CoinTossOutput (List Bool) (List Bool))}
    {L : ℕ} {State : Type}
    (oracle : iI.Channel × List Bool → StateT State PMF (List Bool))
    (hm : ∀ (w : List Bool) (s0 : m.State) (s : State),
      ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith iI 0
        ((m.handle (.inr w)).run s0)) s = PMF.pure ((w ++ w, s0), s))
    (k : ℕ) (w : List Bool) (s0 : m.State) (s : State)
    (hfit : RepliesFitOn m iI (WordInterface.exec coinTossPartyPort ctBitsPort) 0 L oracle
      (OracleComp.iterate (k + 1) ctFeedbackStep w) s0 s) :
    w.length * 2 ^ (k + 1) ≤ L := by
  induction k generalizing w s0 s with
  | zero =>
    rw [OracleComp.iterate_succ_bind] at hfit
    simp only [ctFeedbackStep, queryAdv] at hfit
    cases hfit with
    | query fits _ =>
      have hmem : ((w ++ w, s0), s) ∈ (ProbOracleComp.runWith oracle
          (ProbOracleComp.lowerWith iI 0 ((m.handle (.inr w)).run s0)) s).support := by
        rw [hm w s0 s]
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hlen := fits ((w ++ w, s0), s) hmem
      simp only [WordInterface.exec, WordInterface.sum, WordInterface.net,
        ctBitsPort, WordPort.ofDecoder, Decoder.bits, encBits_apply, List.length_append] at hlen
      omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind] at hfit
    dsimp only [ctFeedbackStep, queryAdv] at hfit
    cases hfit with
    | query _ next =>
      have hmem : ((w ++ w, s0), s) ∈ (ProbOracleComp.runWith oracle
          (ProbOracleComp.lowerWith iI 0 ((m.handle (.inr w)).run s0)) s).support := by
        rw [hm w s0 s]
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hsub := ih (w ++ w) s0 s (by
        simpa only [PFunctor.FreeM.bind_eq_bind, pure_bind] using next ((w ++ w, s0), s) hmem)
      rw [List.length_append] at hsub
      calc w.length * 2 ^ (k + 2) = (w.length + w.length) * 2 ^ (k + 1) := by ring
        _ ≤ L := hsub

private theorem repliesFitOn_of_map {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E} {m : Machine I E}
    {limit L : ℕ} {State : Type} {oracle : iI.Channel × List Bool → StateT State PMF (List Bool)}
    {α β : Type} (f : α → β) {p : ProbOracleComp E α} {s0 : m.State} {s : State}
    (h : RepliesFitOn m iI iE limit L oracle (f <$> p) s0 s) :
    RepliesFitOn m iI iE limit L oracle p s0 s := by
  induction p using OracleComp.induction generalizing s0 s with
  | pure a => exact .pure _ _ _
  | query_bind q cont ih =>
    rcases q with k | q
    · cases h with
      | coin next => exact .coin fun a => ih a (next a)
    · cases h with
      | query fits next => exact .query fits fun x hx => ih x.1.1 (next x hx)

private theorem ct_not_adversaryCap_doubling {NQ NR : Type}
    {net : WordPort (RoutedNetQ 2 CoinTossInput NQ) (RoutedNetR CoinTossOutput NR)}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput NQ NR (List Bool) (List Bool))
    (C : Finset (Fin 2))
    (hm : ∀ (κ : ℕ) (w : List Bool) (s0 : (liftAdversary (A κ C)).State) (s : Unit),
      ProbOracleComp.runWith (fun _ => StateT.lift (PMF.pure []))
        (ProbOracleComp.lowerWith (WordInterface.exec coinTossPartyPort net) 0
          (((liftAdversary (A κ C)).handle (.inr w)).run s0)) s = PMF.pure ((w ++ w, s0), s)) :
    ¬ Computational.AdversaryCap coinTossPartyPort net ctBitsPort A C ctFeedbackEnv := by
  rintro ⟨cap, hcap, hfit⟩
  obtain ⟨c₀, d₀, hbound⟩ := hcap.polyBounded.exists_le
  have hpow : ∀ κ : ℕ, 2 ^ (κ + 1) ≤ c₀ * (2 * κ + 12) ^ d₀ := by
    intro κ
    let e : EnvParam := ⟨κ, 0, []⟩
    obtain ⟨s0, hs0⟩ := PMF.support_nonempty (liftAdversary (A κ C)).init.eval
    have hf := hfit e Unit (fun _ => StateT.lift (PMF.pure [])) () s0 hs0
    dsimp only [ctFeedbackEnv] at hf
    have hmul : 1 * 2 ^ (κ + 1) ≤ cap e :=
      ct_two_pow_mul_le_of_repliesFitOn (fun _ => StateT.lift (PMF.pure []))
        (hm κ) κ [true] s0 () (repliesFitOn_of_map (fun _ => true) hf)
    have hmul' : 2 ^ (κ + 1) ≤ cap e := by simpa using hmul
    have henc : (encEnvParam e).length + 1 ≤ 2 * κ + 12 := by
      simp only [e]
      enc_len [encEnvParam_apply]
    exact hmul'.trans ((hbound e).trans
      (Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left henc d₀)))
  have hev := eventually_mul_add_one_pow_lt_pow ((c₀ : ℝ) * 12 ^ d₀) d₀ (by norm_num : (1 : ℝ) < 2)
  obtain ⟨n, hn⟩ := hev.exists
  have hleR : ((2 ^ (n + 1) : ℕ) : ℝ) ≤ (c₀ : ℝ) * ((2 * (n : ℝ) + 12) ^ d₀) := by
    exact_mod_cast hpow n
  push_cast at hleR
  have h2 : (2 * (n : ℝ) + 12) ^ d₀ ≤ (12 : ℝ) ^ d₀ * ((n : ℝ) + 1) ^ d₀ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d₀
  have hpow2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := by
    rw [pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  nlinarith

/-- `#10521` separation for every `C : Finset (Fin 2)`: uncapped `coinTossTarget` accepts the
echo-doubling composition `(compSim coinTossSim ctDoublingAdv, ctFeedbackEnv)`, and
`ProtocolCap` holds unconditionally, whereas `coinTossExecCutTarget` and `coinTossExecCutSource`
reject it due to failure of `Computational.AdversaryCap`. -/
theorem coinTossing_echoDoubling_separation (C : Finset (Fin 2)) :
    (coinTossTarget (List Bool) (List Bool)).Eligible ctBitsPort
      (compSim coinTossSim ctDoublingAdv) ∧
    (coinTossTarget (List Bool) (List Bool)).Tests coinTossPartyPort ctBitsPort
      (compSim coinTossSim ctDoublingAdv) C ctFeedbackEnv ∧
    (coinTossExecCutSource ctBitsPort).Eligible ctBitsPort ctDoublingAdv ∧
    Computational.ProtocolCap coinTossPartyPort coinTossProtocolNetPort coinTossProtocol
      ctDoublingAdv C ctFeedbackEnv ∧
    Computational.ProtocolCap coinTossPartyPort coinTossBackPort fcoin.toProtocol
      (compSim coinTossSim ctDoublingAdv) C ctFeedbackEnv ∧
    ¬ (coinTossExecCutTarget ctBitsPort).Tests coinTossPartyPort ctBitsPort
      (compSim coinTossSim ctDoublingAdv) C ctFeedbackEnv ∧
    ¬ (coinTossExecCutSource ctBitsPort).Tests coinTossPartyPort ctBitsPort
      ctDoublingAdv C ctFeedbackEnv := by
  have hReal : ¬ Computational.AdversaryCap coinTossPartyPort coinTossRealNetPort ctBitsPort
      ctDoublingAdv C ctFeedbackEnv :=
    ct_not_adversaryCap_doubling ctDoublingAdv C fun κ w s0 s => by
      rcases s0 with ⟨⟩
      dsimp only [liftAdversary, Machine.liftRight, ctDoublingAdv, StateT.run]
      change ProbOracleComp.runWith _ (ProbOracleComp.lowerWith _ 0 (pure (w ++ w, ()))) s = _
      rw [ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
  have hIdeal : ¬ Computational.AdversaryCap coinTossPartyPort coinTossIdealNetPort ctBitsPort
      (compSim coinTossSim ctDoublingAdv) C ctFeedbackEnv :=
    ct_not_adversaryCap_doubling (compSim coinTossSim ctDoublingAdv) C fun κ w s0 s => by
      rcases s0 with ⟨⟨⟩, sS⟩
      dsimp only [liftAdversary, Machine.liftRight, compSim, Machine.comp, ctDoublingAdv,
        StateT.run]
      rw [Machine.runFrom_pure, map_pure]
      change ProbOracleComp.runWith _ (ProbOracleComp.lowerWith _ 0 (pure (w ++ w, ((), sS)))) s = _
      rw [ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
  exact ⟨⟨isPPT_compSim_coinTossSim ctBitsPort ctDoublingAdv_isPPT, trivial⟩,
    ⟨ctFeedbackEnv_isPPT, trivial⟩,
    ⟨ctDoublingAdv_isPPT, trivial⟩,
    protocolCap_coinTossProtocol _ C _,
    protocolCap_fcoin _ C _,
    fun h => hIdeal h.2.1,
    fun h => hReal h.2.2⟩

end CslibFrontierTests.Crypto.UCCoinTossingExecCut

end CoinTossingExecCutTests

/-! ## Broadcast-free `n`-party malicious GMW over Dolev–Strong tests (`#1212`, `#10521`) -/

section MaliciousGMWWordOfDolevStrongTests

namespace CslibFrontierTests.Crypto.UCMaliciousGMWWordOfDolevStrong

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.DolevStrong Cslib.Probability Turing.MultiTapeTM Cslib.ForMathlib
open scoped NNReal

private abbrev dsBitsPort : WordPort (List Bool) (List Bool) :=
  UCCoinTossingExecCut.ctBitsPort

private abbrev DSRealQ (n wIn : ℕ) : Type :=
  RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWOfDolevStrongRealQ n)

private abbrev DSRealR (n wOut : ℕ) : Type :=
  RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWOfDolevStrongRealR n)

/-- One-party, one-bit circuit computing `x₀ ∧ x₀ = x₀` with one gate (`n = 1` boundary). -/
private def dsIdAndCircuit₁ : Circuits.Circuit Circuits.Boolean.signature (1 * 1) (1 * 1) where
  size := 1
  program := .gate .empty ⟨.and, fun _ => .input 0⟩
  outputs _ := .gate 0

/-- Three-party, one-bit-per-party circuit with outputs `x₀ ∧ x₁`, `(x₀ ∧ x₁) ∨ x₂`, and `x₂`. -/
private def dsAndOrCircuit₃ : Circuits.Circuit Circuits.Boolean.signature (3 * 1) (3 * 1) where
  size := 2
  program := .gate (.gate .empty ⟨.and, fun | 0 => .input 0 | 1 => .input 1⟩)
    ⟨.or, fun | 0 => .gate 0 | 1 => .input 2⟩
  outputs := fun | 0 => .gate 0 | 1 => .gate 1 | 2 => .input 2

/-- Zero-gate, zero-output circuit for arbitrary `(n, wIn)` boundary checks. -/
private def dsEmptyOutCircuit (n wIn : ℕ) :
    Circuits.Circuit Circuits.Boolean.signature (n * wIn) (n * 0) where
  size := 0
  program := .empty
  outputs i := Fin.elim0 (Nat.mul_zero n ▸ i)

-- Computability witnesses (non-`noncomputable` bindings across the `module` boundary).
private def dsProto₃ := maliciousGMWWordProtocolOfDolevStrong 3 1 1 1 dsAndOrCircuit₃
private def dsSim₃ := maliciousGMWWordSimOfDolevStrong 3 1 1 1 dsAndOrCircuit₃

/-- Scaling strict-PPT auxiliary-input sampler emitting `encUnary κ` (bit length `κ`). -/
private def dsUnaryDraw : Computational.Sampler := fun κ => pure (encUnary κ)

private theorem dsUnaryDraw_isPPTOn : IsPPTOn encUnary encBits dsUnaryDraw :=
  (ComputableInPolyTime.of_eq fun _ => rfl :
    ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn

private theorem gmwCapVal_dsAndOr₃ : gmwCapVal 3 1 1 dsAndOrCircuit₃ = 17 := by
  rw [gmwCapVal_eq, gmwOutBase_eq]
  rfl

private theorem dsErr₃_bounds :
    (0 : ℝ≥0) < authGMWWordErr 3 (gmwCap 3 1 1 dsAndOrCircuit₃) 20 ∧
      authGMWWordErr 3 (gmwCap 3 1 1 dsAndOrCircuit₃) 20 = 2550 / 2 ^ 21 ∧
      authGMWWordErr 3 (gmwCap 3 1 1 dsAndOrCircuit₃) 20 < 1 := by
  have heq : authGMWWordErr 3 (gmwCap 3 1 1 dsAndOrCircuit₃) 20 = 2550 / 2 ^ 21 := by
    simp only [authGMWWordErr, gmwCap, gmwCapVal_dsAndOr₃, inv_pow, div_eq_mul_inv]
    norm_num
  exact ⟨heq.symm ▸ by norm_num, heq, heq.symm ▸ by norm_num⟩

/-- Slot-`0` Dolev–Strong broadcast query of party `0` for any `n ≥ 1`. -/
private def dsSlot0BroadcastQuery (n : ℕ) [NeZero n] : DSRealQ n 1 :=
  .inr (.inr (.inr (.sub 0 (.inl ((0 : Fin n), (⟨0, 0⟩, .broadcast [true]))))))

/-- Slot-`0` Dolev–Strong `fMultiSyncSigWord` `.advanceRound` backdoor query for any `n ≥ 1`. -/
private def dsSlot0AdvanceQuery (n : ℕ) [NeZero n] : DSRealQ n 1 :=
  .inr (.inr (.inr (.sub 0 (.inr (.inr (.inr (⟨0, 0⟩, .advanceRound)))))))

/-- Outer scheduling `.recv` query activating party `i` to poll `openReady 0 0 i`. -/
private def dsRecvQuery (n : ℕ) [NeZero n] (i : Fin n) : DSRealQ n 1 :=
  .inr (.inr (.inr (.outer (.recv i (.openReady 0 0 i)))))

private theorem computable_sfeInput_queryOn (n : ℕ) [NeZero n] {α : Type} {enc : α ↪ List Bool}
    {b : α → Bool} (hb : ComputableInPolyTime b enc encBool) (i : Fin n) :
    ComputableInPolyTime (fun a => (sfePartyPort n 1 1).query (i, .input fun _ => b a))
      enc encBits := by
  convert ComputableInPolyTime.ite hb
    (.const ((sfePartyPort n 1 1).query (i, .input fun _ => true)))
    (.const ((sfePartyPort n 1 1).query (i, .input fun _ => false))) using 2 with a
  cases b a <;> rfl

/-- Interactive environment over `maliciousGMWWordOfDolevStrongRealNetPort 3 1 1`: submits
`z.headD false` through party `2`, triggers slot-`0` Dolev–Strong `.broadcast` and `.advanceRound`
plus outer `.recv` through the adversary, and polls party `2`'s output. -/
private def dsNetPollEnv₃ :
    Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (DSRealQ 3 1) (DSRealR 3 1) := fun _ z => do
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _)
    (.inl ((2 : Fin 3), .input fun _ => z.headD false))
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _) (.inr (dsSlot0BroadcastQuery 3))
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _) (.inr (dsSlot0AdvanceQuery 3))
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _) (.inr (dsRecvQuery 3 1))
  let o ← ProbOracleComp.query (spec := execSpec 3 _ _ _ _) (.inl ((2 : Fin 3), .query))
  pure (o.isSome || z.headD false)

private theorem dsNetPollEnv₃_isPPT :
    dsNetPollEnv₃.IsPPT (sfePartyPort 3 1 1) (maliciousGMWWordOfDolevStrongRealNetPort 3 1 1) := by
  let port := maliciousGMWWordOfDolevStrongRealNetPort 3 1 1
  let iE := WordInterface.exec (sfePartyPort 3 1 1) port
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_sfeInput_queryOn 3 hb 2) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (port.query (dsSlot0BroadcastQuery 3))) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (port.query (dsSlot0AdvanceQuery 3))) hlim
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (port.query (dsRecvQuery 3 1))) hlim
  have hq₅ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfePartyPort 3 1 1).query ((2 : Fin 3), .query))) hlim
  have _ := (sfePartyPort 3 1 1).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfePartyPort 3 1 1).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.seq (hq₄.seq (hq₅.bind_with
    (second := fun e u => pure (((sfePartyPort 3 1 1).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn))))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [dsNetPollEnv₃, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem dsNetPollEnv₃_cost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort 3 1 1)
          (maliciousGMWWordOfDolevStrongRealNetPort 3 1 1)).requestCost
        (dsNetPollEnv₃ κ z) (B (κ, z)) := by
  let port := maliciousGMWWordOfDolevStrongRealNetPort 3 1 1
  have _ := computable_sfeInput_queryOn 3 (enc := encProd encUnary encBits)
    (b := fun p : ℕ × List Bool => p.2.headD false) (by realize_ppt) 2
  exact ⟨fun p =>
      ((sfePartyPort 3 1 1).query ((2 : Fin 3), .input fun _ => p.2.headD false)).length + 1 +
      (((port.query (dsSlot0BroadcastQuery 3)).length + 1) +
      (((port.query (dsSlot0AdvanceQuery 3)).length + 1) +
      (((port.query (dsRecvQuery 3 1)).length + 1) +
      ((((sfePartyPort 3 1 1).query ((2 : Fin 3), .query)).length + 1) + 0)))),
    by realize_ppt, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ =>
              (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Genuinely `(κ, z)`-scaling environment over `dsBitsPort` for any `n ≥ 1`: inputs
`z.headD false` to party `0`, sends the `(κ + z.length)`-bit control word `encUnary κ ++ z`, and
polls party `0`. -/
private def dsScalingMsgEnv (n : ℕ) [NeZero n] :
    Environment n (SFEInput (BitString 1)) (SFEOutput (BitString 1)) (List Bool) (List Bool) :=
  fun κ z => do
    let _ ← ProbOracleComp.query (spec := execSpec n _ _ _ _)
      (.inl ((0 : Fin n), .input fun _ => z.headD false))
    let _ ← ProbOracleComp.query (spec := execSpec n _ _ _ _) (.inr (encUnary κ ++ z))
    let o ← ProbOracleComp.query (spec := execSpec n _ _ _ _) (.inl ((0 : Fin n), .query))
    pure (o.isSome || z.headD false)

private theorem dsScalingMsgEnv_isPPT (n : ℕ) [NeZero n] :
    (dsScalingMsgEnv n).IsPPT (sfePartyPort n 1 1) dsBitsPort := by
  let iE := WordInterface.exec (sfePartyPort n 1 1) dsBitsPort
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
    (computable_sfeInput_queryOn n hb 0) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ()) hmsg hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfePartyPort n 1 1).query ((0 : Fin n), .query))) hlim
  have _ := (sfePartyPort n 1 1).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfePartyPort n 1 1).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.bind_with
    (second := fun e u => pure (((sfePartyPort n 1 1).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [dsScalingMsgEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem dsScalingMsgEnv_cost (n : ℕ) [NeZero n] :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort n 1 1) dsBitsPort).requestCost
        (dsScalingMsgEnv n κ z) (B (κ, z)) := by
  have _ := computable_sfeInput_queryOn n (enc := encProd encUnary encBits)
    (b := fun p : ℕ × List Bool => p.2.headD false) (by realize_ppt) 0
  refine ⟨fun p =>
      ((sfePartyPort n 1 1).query ((0 : Fin n), .input fun _ => p.2.headD false)).length + 1 +
      (((dsBitsPort.query (encUnary p.1 ++ p.2)).length + 1) +
      ((((sfePartyPort n 1 1).query ((0 : Fin n), .query)).length + 1) + 0)),
    ?_, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩
  have hlen (p : ℕ × List Bool) :
      (dsBitsPort.query (encUnary p.1 ++ p.2)).length = p.1 + p.2.length := by
    change (encBits (encUnary p.1 ++ p.2)).length = _
    simp only [encBits_apply, List.length_append, encUnary_apply, List.length_replicate]
  simp only [hlen]
  realize_ppt

private theorem not_const_cost_dsScalingMsgEnv (n : ℕ) [NeZero n] (M : ℕ) :
    (¬ ∀ κ, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort n 1 1) dsBitsPort).requestCost
        (dsScalingMsgEnv n κ []) M) ∧
    (¬ ∀ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort n 1 1) dsBitsPort).requestCost
        (dsScalingMsgEnv n 0 z) M) := by
  have step (κ : ℕ) (z : List Bool)
      (h : OracleComp.IsCostBounded (WordInterface.exec (sfePartyPort n 1 1) dsBitsPort).requestCost
        (dsScalingMsgEnv n κ z) M) : κ + z.length + 1 ≤ M := by
    have h₁ := (OracleComp.IsCostBounded.liftBind_iff.mp h).2 none
    have h₂ := (OracleComp.IsCostBounded.liftBind_iff.mp h₁).1
    have hq : ((WordInterface.exec (sfePartyPort n 1 1) dsBitsPort).requestCost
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

/-- Stateless adversary that ignores the network and replies `w ++ w` to every control word `w`. -/
private def dsDoublingAdv {n : ℕ} {NQ NR : Type} : Adversary n (List Bool) (List Bool) NQ NR :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle w _ := pure (w ++ w, PUnit.unit) }

private theorem dsDoublingAdv_isPPT {n : ℕ} {NQ NR : Type} {net : WordPort NQ NR} :
    (dsDoublingAdv (n := n) (NQ := NQ) (NR := NR)).IsPPT net dsBitsPort := by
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

private theorem dsDoublingAdv_steady {n : ℕ} {NQ NR : Type} {net : WordPort NQ NR} :
    SteadyAdversaryAdmissible net dsBitsPort (dsDoublingAdv (n := n) (NQ := NQ) (NR := NR)) where
  steady := by
    obtain ⟨a⟩ := dsDoublingAdv_isPPT (n := n) (net := net)
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Environment feeding each control reply back as the next request for `κ + 1` rounds. -/
private def dsFeedbackEnv {n : ℕ} {In Out : Type} :
    Environment n In Out (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query (spec := execSpec n In Out (List Bool) (List Bool)) (.inr w))
    [true]
  pure true

private theorem dsFeedbackEnv_isPPT {n : ℕ} {In Out : Type}
    {party : WordPort (Fin n × In) (Option Out)} :
    (dsFeedbackEnv (n := n) (In := In) (Out := Out)).IsPPT party dsBitsPort := by
  let iE := WordInterface.exec party dsBitsPort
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
  rw [dsFeedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem ds_two_pow_mul_le_of_repliesFitOn {n : ℕ} {In Out ιI : Type} {I : ιI → Type}
    {iI : WordInterface I} {party : WordPort (Fin n × In) (Option Out)}
    {M : Machine I (execSpec n In Out (List Bool) (List Bool))}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool → ProbOracleComp (execSpec n In Out (List Bool) (List Bool)) Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec party dsBitsPort) 0 L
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

private theorem not_adversaryCap_dsFeedbackEnv {n : ℕ} {In Out NQ NR : Type}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NQ NR}
    {S : Adversary n (List Bool) (List Bool) NQ NR} (Cset : Finset (Fin n))
    (hS : ∀ κ w s, ∃ s', ((S κ Cset).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap party net dsBitsPort S Cset dsFeedbackEnv := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s₀, hs₀⟩ := (S κ Cset).init.eval.support_nonempty
  have h := ds_two_pow_mul_le_of_repliesFitOn (M := liftAdversary (S κ Cset)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

/-- Stateful adversary storing the encoded network reply to a fixed query `q` across activations. -/
private def dsStashAdv {n : ℕ} {Q R : Type} (net : WordPort Q R) (q : Q) :
    Adversary n (List Bool) (List Bool) Q R := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => (fun r => (s, net.reply r)) <$> queryNet q }

private theorem dsStashAdv_isPPT {n : ℕ} {Q R : Type} (net : WordPort Q R) (q : Q) :
    (dsStashAdv (n := n) net q).IsPPT net dsBitsPort := by
  let iN := WordInterface.net net
  let EArg :=
    encHandlerCall (encPPTParam n) (encFinite (WordInterface.net dsBitsPort).Channel) encBits
  obtain ⟨bound, hbound, hle⟩ := iN.exists_polyBounded_reply_take (n := n)
  have hq := iN.isOraclePPTOn_lowerWith_query (input := EArg) (query := fun _ => q)
    (limit := fun x => x.1.replyBound) (.const _) (.const _) (by
      unfold EArg encHandlerCall
      fun_prop)
  refine ⟨{ codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
            init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
            handle := (hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt)).of_eq fun _ => ?_
            normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
            growth := fun p _ => bound p
            growth_poly := hbound.comp
              (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length
            preserve := fun p _ _ _ hy => ?_ }⟩
  · dsimp only [wordHandle, dsStashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map, Functor.map_map]
    rfl
  · dsimp only [wordHandle, dsStashAdv, StateT.run] at hy
    rw [ProbOracleComp.lowerWith_map, Functor.map_map] at hy
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q hr
    have hb := hle p q u
    rw [List.take_of_length_le hu] at hb
    exact hb.trans (Nat.le_add_left _ _)

private theorem dsStashAdv_cost {n : ℕ} {Q R : Type} (net : WordPort Q R) (q : Q) :
    AdversaryRequestCostBounded net dsBitsPort (dsStashAdv (n := n) net q) :=
  ⟨fun _ _ => (net.query q).length + 1, .const _, fun _ _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩

private theorem not_steady_dsStashAdv {n : ℕ} {Q R : Type} (net : WordPort Q R) (q : Q) {r : ℕ → R}
    (hr : Function.Injective r) :
    ¬ SteadyAdversaryAdmissible net dsBitsPort (dsStashAdv (n := n) net q) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let s₀ : (dsStashAdv (n := n) net q 0 ∅).State := ([] : List Bool)
  let st (k : ℕ) : (dsStashAdv (n := n) net q 0 ∅).State := net.reply (r k)
  let req : (WordInterface.net dsBitsPort).Channel × List Bool := ((), [])
  refine Set.infinite_of_injective_forall_mem (f := fun k => (cert.codec 0 ∅).enc (st k))
    (fun _ _ h => hr (net.reply.injective ((cert.codec 0 ∅).enc.injective h))) (fun k => ?_)
    (List.finite_length_le Bool (((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ []))
  let cap := (net.reply (r k)).length
  have hmem : (encBits [], (cert.codec 0 ∅).enc (st k)) ∈ OracleComp.support
      (wordHandle (dsStashAdv (n := n) net q) (WordInterface.net net) (WordInterface.net dsBitsPort)
        cert.codec ⟨0, cap, ∅⟩ req ((cert.codec 0 ∅).enc s₀)) := by
    rw [wordHandle, WordCodec.decode_enc]
    dsimp only [dsStashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨r k,
      (WordInterface.net net).mem_support_lowerWith_query q (r k) cap le_rfl, rfl⟩
  exact (cert.preserve ⟨0, cap, ∅⟩ req s₀ _ hmem).trans
    (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ cap []) _)

private theorem dsDeliveredReply_injective (n : ℕ) :
    Function.Injective (fun k : ℕ =>
      ((.inr (.inr (.inr (.inr ⟨(0 : Fin (pairCount n + 2)),
        .inl (some (.delivered (some (List.replicate k true))))⟩)))) : DSRealR n 1)) := by
  intro _ _ h
  have h₁ := eq_of_heq
    (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))).2
  have h₂ := BroadcastOutput.delivered.inj (Option.some.inj (Sum.inl.inj h₁))
  simpa using congrArg List.length (Option.some.inj h₂)

/-- Single-query environment polling party `i`'s SFE output and returning `Option.isSome`. -/
private def dsPollOnceEnv (n : ℕ) (i : Fin n) {Q R : Type} :
    Environment n (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R :=
  fun _ _ => do
    let o ← queryParty i .query
    pure o.isSome

private theorem dsPollOnceEnv_isPPT (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    (port : WordPort Q R) :
    (dsPollOnceEnv n i).IsPPT (sfePartyPort n 1 1) port := by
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
    simp only [dsPollOnceEnv, queryParty, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.elim_inl]
    rfl

private theorem dsPollOnceEnv_cost (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    (port : WordPort Q R) :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (sfePartyPort n 1 1) port).requestCost
        (dsPollOnceEnv n i (Q := Q) (R := R) κ z) (B (κ, z)) :=
  ⟨fun _ => ((sfePartyPort n 1 1).query (i, .query)).length + 1 + 0, .const _, fun _ _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Broken protocol returning `some (.output fun _ => true)` on `.query` with no inputs given. -/
private def dsPrematureSFE (n : ℕ) :
    Protocol n (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl (_, .query) => pure (some (.output fun _ => true))
        | .inl _ => pure none
        | .inr _ => pure (.inl ()) }

private theorem eval_dsPollOnce_fsfe (n : ℕ)
    (C : Circuits.Circuit Circuits.Boolean.signature (n * 1) (n * 1))
    (Cset : Finset (Fin n)) {i : Fin n} (hi : i ∉ Cset)
    (S : ExecAdversary n (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor n) (SFEBackdoorReply n) (DSRealQ n 1) (DSRealR n 1))
    (κ : ℕ) (z : List Bool) :
    (exec (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol S Cset
      (dsPollOnceEnv n i) κ z).eval = PMF.pure false := by
  let F := (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol
  let MI := execMachine F S κ Cset
  let s₀ : SFEState n (BitString 1) := {}
  let mk (sA : (S κ Cset).State) : MI.State := (sA, s₀)
  have hinit : MI.init.eval = (S κ Cset).init.eval.map mk := by
    change ((S κ Cset).init >>= fun sA => pure (sA, s₀)).eval = _
    rw [ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    rfl
  change (MI.run (dsPollOnceEnv n i κ z)).eval = _
  rw [Machine.eval_run_eq_bind_closeEval, hinit, PMF.bind_map]
  refine Eq.trans (congrArg (PMF.bind (S κ Cset).init.eval) (funext fun sA => ?_))
    (PMF.bind_const _ _)
  have hs : (MI.handle (.inl (i, .query))).run (mk sA) = pure (none, mk sA) := by
    refine (execMachine_handle_inl_of_notMem F S κ Cset hi .query (mk sA)).trans ?_
    change (fun p : Option (SFEOutput (BitString 1)) × SFEState n (BitString 1) =>
      (p.1, (sA, p.2))) <$> ProbOracleComp.sample (pure (none, s₀)) = _
    rw [ProbOracleComp.sample_pure, map_pure]
    rfl
  dsimp only [Function.comp_apply, dsPollOnceEnv, queryParty]
  rw [Machine.runFrom_bind, Machine.runFrom_query, hs, pure_bind, Machine.runFrom_pure,
    Machine.closeEval_pure, PMF.pure_map]
  rfl

-- 1. Computable bindings, `n = 0` port emptiness, and routed/unrouted port round-trips plus
-- slot-wire separation at `n = 1` (slots 0, 1) and `n = 3` (slots 0, 1, 2).
private example (R : Type) :
    let u₁ := maliciousGMWWordOfDolevStrongNetPort 1
    let p₁ := maliciousGMWWordOfDolevStrongRealNetPort 1 1 1
    let p₃ := maliciousGMWWordOfDolevStrongRealNetPort 3 1 1
    let e₀ : Fin (pairCount 3) := ⟨0, by decide⟩
    let q₁ : DSRealQ 3 1 :=
      .inr (.inr (.inr (.sub (0 : Fin (pairCount 3 + 1)).succ (.inl (0, .queryCommit 0 2)))))
    let q₂ : DSRealQ 3 1 := .inr (.inr (.inr (.sub e₀.succ.succ (.inr (.queryMul 0)))))
    let r₀ : DSRealR 1 1 := .inr (.inr (.inr (.inr ⟨0, .inr (.inl .ack)⟩)))
    let r₂ : DSRealR 3 1 := .inr (.inr (.inr (.inr ⟨e₀.succ.succ, .inr .ack⟩)))
    dsProto₃ = compose (maliciousGMWAuthHybrid 3 1 1 dsAndOrCircuit₃)
        (authGMWWordProtocolOfDolevStrong 3 1 (gmwCap 3 1 1 dsAndOrCircuit₃)) ∧
      dsSim₃ = compSim (maliciousGMWAuthSim 3 1 1 dsAndOrCircuit₃)
        (hybridSim (authGMWWordSimOfDolevStrong 3 1 (gmwCap 3 1 1 dsAndOrCircuit₃))) ∧
      IsEmpty (WordPort (Fin 0 × SFEInput (BitString 1)) R) ∧
      IsEmpty (WordPort (AuthGMWOfDolevStrongSubBackQ 0 0) R) ∧
      u₁.queryDecoder.decode (u₁.query (.inl ())) = .inl () ∧
      p₁.queryDecoder.decode (p₁.query (dsSlot0AdvanceQuery 1)) = dsSlot0AdvanceQuery 1 ∧
      p₁.replyDecoder.decode (p₁.reply r₀) = r₀ ∧
      p₃.queryDecoder.decode (p₃.query (dsSlot0BroadcastQuery 3)) = dsSlot0BroadcastQuery 3 ∧
      p₃.queryDecoder.decode (p₃.query q₁) = q₁ ∧
      p₃.queryDecoder.decode (p₃.query q₂) = q₂ ∧
      p₃.replyDecoder.decode (p₃.reply r₂) = r₂ ∧
      p₃.query (dsSlot0AdvanceQuery 3) ≠ p₃.query q₁ ∧
      p₃.query q₁ ≠ p₃.query q₂ := by
  intro u₁ p₁ p₃ e₀ q₁ q₂ r₀ r₂
  refine ⟨rfl, rfl, ⟨fun p => (p.queryDecoder.decode []).1.elim0⟩,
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

-- 2. Polymorphic concrete `RuntimeBudget` and asymptotic `EmulatesOn` (uncapped and `execCut`)
-- plus zero-width / zero-output and `(n, t)` instantiations.
private example (n t wIn wOut : ℕ) [NeZero n]
    (C : Circuits.Circuit Circuits.Boolean.signature (n * wIn) (n * wOut))
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (maliciousGMWWordOfDolevStrongThresholdRuntimeSource n t wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
        (maliciousGMWAuthTarget n wIn wOut Q R) (fun _ => 0))
      (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCap n wIn wOut C) κ) ∧
    Computational.EmulatesOn (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfDolevStrongThresholdSource n t wIn wOut control)
      (maliciousGMWAuthTarget n wIn wOut Q R)
      (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol ∧
    Computational.ConcreteEmulates
      (maliciousGMWWordOfDolevStrongExecCutThresholdRuntimeSource n t wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
        (maliciousGMWAuthExecCutTarget n wIn wOut C control) (fun _ => 0))
      (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCap n wIn wOut C) κ) ∧
    Computational.EmulatesOn (sfePartyPort n wIn wOut) control
      (maliciousGMWWordOfDolevStrongExecCutThresholdSource n t wIn wOut control)
      (maliciousGMWAuthExecCutTarget n wIn wOut C control)
      (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol ∧
    (maliciousGMWWordProtocolOfDolevStrong 4 2 0 0 (dsEmptyOutCircuit 4 0)).IsPPT
      (sfePartyPort 4 0 0) (maliciousGMWWordOfDolevStrongNetPort 4) ∧
    (maliciousGMWWordSimOfDolevStrong 2 0 1 0 (dsEmptyOutCircuit 2 1)).IsPPT
      (gmwAuthIdealNetPort 2 1 0) (maliciousGMWWordOfDolevStrongRealNetPort 2 1 0) :=
  ⟨maliciousGMWWordOfDolevStrong_concreteEmulates_of_syncBarrier_of_card_le
      n t wIn wOut C control,
    maliciousGMWWordOfDolevStrong_emulatesOn_admissible_of_syncBarrier_of_card_le
      n t wIn wOut C control,
    maliciousGMWWordOfDolevStrong_execCut_concreteEmulates_of_syncBarrier_of_card_le
      n t wIn wOut C control,
    maliciousGMWWordOfDolevStrong_emulatesOn_execCut_admissible_of_syncBarrier_of_card_le
      n t wIn wOut C control,
    maliciousGMWWordProtocolOfDolevStrong_isPPT_of_fixedFinite 4 2 0 0 (dsEmptyOutCircuit 4 0),
    maliciousGMWWordSimOfDolevStrong_isPPT_of_fixedFinite 2 0 1 0 (dsEmptyOutCircuit 2 1)⟩

-- 3. Single-party (`n = 1`) non-vacuity for every `t` and every `Cset : Finset (Fin 1)`, plus
-- exact slot-`0` expansion at `n = 0` and `n = 3` (including above-threshold `{0, 1}` at `t = 1`).
private example (t : ℕ) (C : Circuits.Circuit Circuits.Boolean.signature (1 * 1) (1 * 1))
    (Cset : Finset (Fin 1)) (κ : ℕ) (z : List Bool)
    (Z₀ : Environment 0 (SFEInput (BitString 1)) (SFEOutput (BitString 0))
      (DSRealQ 0 1) (DSRealR 0 0)) :
    let port := maliciousGMWWordOfDolevStrongRealNetPort 1 1 1
    let π := maliciousGMWWordProtocolOfDolevStrong 1 t 1 1 C
    let F := (fsfe (MPC.circuitFunctionality 1 1 1 C)).toProtocol
    let S := maliciousGMWWordSimOfDolevStrong 1 t 1 1 C
    let D₁ := dummyAdversary 1 (DSRealQ 1 1) (DSRealR 1 1)
    let Z₁ : Environment 1 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) _ _ := fun _ _ => do
      let _ ← ProbOracleComp.query (spec := execSpec 1 _ _ _ _) (.inr (dsRecvQuery 1 0))
      pure true
    π.IsPPT (sfePartyPort 1 1 1) (maliciousGMWWordOfDolevStrongNetPort 1) ∧
    S.IsPPT (gmwAuthIdealNetPort 1 1 1) port ∧
    (maliciousGMWWordOfDolevStrongThresholdSource 1 t 1 1 port).Eligible port D₁ ∧
    (exec π D₁ Cset Z₁ κ z).eval = (exec F (compSim S D₁) Cset Z₁ κ z).eval ∧
    authGMWWordErr 1 (gmwCap 1 1 1 C) κ = 0 ∧
    (maliciousGMWAuthExecCutTarget 1 1 1 dsIdAndCircuit₁ dsBitsPort).Tests
      (sfePartyPort 1 1 1) dsBitsPort
      (compSim (maliciousGMWWordSimOfDolevStrong 1 t 1 1 dsIdAndCircuit₁) (dsDoublingAdv (n := 1)))
      Cset (dsScalingMsgEnv 1) ∧
    (exec (maliciousGMWWordProtocolOfDolevStrong 0 0 1 0 (dsEmptyOutCircuit 0 1))
        (dummyAdversary 0 _ _) ∅ Z₀ κ z).eval =
      (exec (compose (maliciousGMWAuthHybrid 0 1 0 (dsEmptyOutCircuit 0 1))
        (composeHetFamily (authGMWHybridWordOfBC 0 (gmwCap 0 1 0 (dsEmptyOutCircuit 0 1)))
          (singleSlotProto (SubIn := AuthGMWBCSubIn 0) (SubOut := AuthGMWBCSubOut 0)
            (compose (multiDSHybrid 0 0
                (authGMWBCCap 0 (gmwCap 0 1 0 (dsEmptyOutCircuit 0 1))) multiBCBitMsgCap)
              (fMultiSyncSigWord 0 1
                (authGMWBCCap 0 (gmwCap 0 1 0 (dsEmptyOutCircuit 0 1)))
                multiBCBitMsgCap).toProtocol)
            (authGMWSubFamilyWord 0 (gmwCap 0 1 0 (dsEmptyOutCircuit 0 1))))))
        (dummyAdversary 0 _ _) ∅ Z₀ κ z).eval ∧
    (exec dsProto₃ (dummyAdversary 3 _ _) {0, 1} dsNetPollEnv₃ κ z).eval =
      (exec (compose (maliciousGMWAuthHybrid 3 1 1 dsAndOrCircuit₃)
        (composeHetFamily (authGMWHybridWordOfBC 3 (gmwCap 3 1 1 dsAndOrCircuit₃))
          (singleSlotProto (SubIn := AuthGMWBCSubIn 3) (SubOut := AuthGMWBCSubOut 3)
            (compose (multiDSHybrid 3 1
                (authGMWBCCap 3 (gmwCap 3 1 1 dsAndOrCircuit₃)) multiBCBitMsgCap)
              (fMultiSyncSigWord 3 2
                (authGMWBCCap 3 (gmwCap 3 1 1 dsAndOrCircuit₃)) multiBCBitMsgCap).toProtocol)
            (authGMWSubFamilyWord 3 (gmwCap 3 1 1 dsAndOrCircuit₃)))))
        (dummyAdversary 3 _ _) {0, 1} dsNetPollEnv₃ κ z).eval := by
  intro port π F S D₁ Z₁
  have hA : (maliciousGMWWordOfDolevStrongExecCutThresholdSource 1 t 1 1 dsBitsPort).Eligible
      dsBitsPort (dsDoublingAdv (n := 1)) := ⟨dsDoublingAdv_isPPT, dsDoublingAdv_steady⟩
  have hCt : Cset.card ≤ t ∨ Cset = Finset.univ :=
    (card_le_pred_or_eq_univ Cset).imp_left fun h => h.trans (Nat.zero_le t)
  exact ⟨maliciousGMWWordProtocolOfDolevStrong_isPPT_of_fixedFinite 1 t 1 1 C,
    maliciousGMWWordSimOfDolevStrong_isPPT_of_fixedFinite 1 t 1 1 C,
    maliciousGMWWordOfDolevStrongThresholdSource_eligible_dummy 1 t 1 1,
    eval_exec_maliciousGMWWordOfDolevStrong_one_eq t 1 1 C D₁ Cset Z₁ κ z,
    by simp [authGMWWordErr],
    (maliciousGMWWordOfDolevStrong_execCut_admissible_witness_of_syncBarrier_of_card_le
      1 t 1 1 dsIdAndCircuit₁ dsBitsPort hA).carry Cset (dsScalingMsgEnv 1)
        ⟨dsScalingMsgEnv_isPPT 1, hCt, dsScalingMsgEnv_cost 1⟩,
    eval_exec_maliciousGMWWordProtocolOfDolevStrong_eq_compose 0 0 1 0 (dsEmptyOutCircuit 0 1)
      (dummyAdversary 0 _ _) ∅ Z₀ κ z,
    eval_exec_maliciousGMWWordProtocolOfDolevStrong_eq_compose 3 1 1 1 dsAndOrCircuit₃
      (dummyAdversary 3 _ _) {0, 1} dsNetPollEnv₃ κ z⟩

-- 4. Sharp `n = 0`, `∅`, `Finset.univ`, `n = 2`, and `n = 3` numeric error bounds at `κ = 20`
-- (including `t = 0` exactness at `∅`/`univ`, `|Cset| = 1` at `t = 1`, `|Cset| = 2` at `t = 2`,
-- and strict inequality `0 < 850 / 2^21 < authGMWWordErr < 1`).
private example (n t wIn wOut : ℕ)
    (C : Circuits.Circuit Circuits.Boolean.signature (n * wIn) (n * wOut))
    (C₂ : Circuits.Circuit Circuits.Boolean.signature (2 * 1) (2 * 1))
    {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n) Q R)
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (A₃ : ExecAdversary 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (Unit ⊕ AuthGMWOfDolevStrongRealQ 3) (Unit ⊕ AuthGMWOfDolevStrongRealR 3) Q R)
    (Z₃ : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R)
    (Z₀ : Environment 0 (SFEInput (BitString 1)) (SFEOutput (BitString 0))
      (DSRealQ 0 1) (DSRealR 0 0))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWWordProtocolOfDolevStrong 0 0 1 0 (dsEmptyOutCircuit 0 1))
        (fsfe (MPC.circuitFunctionality 0 1 0 (dsEmptyOutCircuit 0 1))).toProtocol
        (dummyAdversary 0 _ _)
        (maliciousGMWWordSimOfDolevStrong 0 0 1 0 (dsEmptyOutCircuit 0 1)) ∅ Z₀ κ z = 0 ∧
    (exec (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C) A ∅ Z κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (compSim (maliciousGMWWordSimOfDolevStrong n t wIn wOut C) A) ∅ Z κ z).eval ∧
    (exec (maliciousGMWWordProtocolOfDolevStrong n t wIn wOut C) A Finset.univ Z κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (compSim (maliciousGMWWordSimOfDolevStrong n t wIn wOut C) A) Finset.univ Z κ z).eval ∧
    0 < authGMWWordErr 2 (gmwCap 2 1 1 C₂) κ ∧
    advantage dsProto₃ (fsfe (MPC.circuitFunctionality 3 1 1 dsAndOrCircuit₃)).toProtocol
        A₃ (compSim dsSim₃ A₃) {0} Z₃ 20 z ≤ 850 / 2 ^ 21 ∧
    advantage (maliciousGMWWordProtocolOfDolevStrong 3 2 1 1 dsAndOrCircuit₃)
        (fsfe (MPC.circuitFunctionality 3 1 1 dsAndOrCircuit₃)).toProtocol
        A₃ (compSim (maliciousGMWWordSimOfDolevStrong 3 2 1 1 dsAndOrCircuit₃) A₃)
        {0, 1} Z₃ 20 z ≤ 850 / 2 ^ 21 ∧
    (0 : ℝ≥0) < 850 / 2 ^ 21 ∧
    (850 : ℝ≥0) / 2 ^ 21 < authGMWWordErr 3 (gmwCap 3 1 1 dsAndOrCircuit₃) 20 ∧
    authGMWWordErr 3 (gmwCap 3 1 1 dsAndOrCircuit₃) 20 < 1 := by
  have hc32 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  refine ⟨nonpos_iff_eq_zero.mp ?_,
    eval_exec_maliciousGMWWordOfDolevStrong_eq_of_empty_or_univ n t wIn wOut C A (.inl rfl) Z κ z,
    eval_exec_maliciousGMWWordOfDolevStrong_eq_of_empty_or_univ n t wIn wOut C A (.inr rfl) Z κ z,
    ?_, ?_, ?_, by norm_num, dsErr₃_bounds.2.1.symm ▸ by norm_num, dsErr₃_bounds.2.2⟩
  · simpa using advantage_maliciousGMWWordOfDolevStrong_dummy_le 0 0 1 0 (dsEmptyOutCircuit 0 1)
      (Cset := ∅) (.inl (by decide)) Z₀ κ z
  · have hcap : (0 : ℝ≥0) < (gmwCapVal 2 1 1 C₂ : ℝ≥0) := by
      exact_mod_cast gmwCapVal_pos 2 1 1 C₂
    have hmid : (0 : ℝ≥0) < ((2 * (2 - 1) * (κ + 5) : ℕ) : ℝ≥0) := by
      exact_mod_cast Nat.mul_pos (by decide : 0 < 2 * (2 - 1)) (Nat.succ_pos _)
    exact mul_pos (mul_pos hcap hmid) (by positivity)
  · exact (advantage_maliciousGMWWordOfDolevStrong_compSim_le 3 1 1 1 dsAndOrCircuit₃ A₃
      (Cset := {0}) (.inl (by decide)) Z₃ 20 z).trans_eq (by
        simp only [Finset.card_singleton, gmwCapVal_dsAndOr₃, inv_pow, div_eq_mul_inv]
        norm_num)
  · exact (advantage_maliciousGMWWordOfDolevStrong_compSim_le 3 2 1 1 dsAndOrCircuit₃ A₃
      (Cset := {0, 1}) (.inl (by decide)) Z₃ 20 z).trans_eq (by
        simp only [hc32, gmwCapVal_dsAndOr₃, inv_pow, div_eq_mul_inv]
        norm_num)

/-- Shared asymptotic positive non-vacuity closeout at `n = 3` on `dsAndOrCircuit₃` with
`dsNetPollEnv₃` and `dsUnaryDraw`, covering uncapped and `Profile.execCut` dummy/admissible
witnesses, real-side `ExecCap`, and closed ideal and real strict-PPT output laws. -/
private theorem dsCloseout₃ (t : ℕ) (Cset : Finset (Fin 3))
    (hC : Cset.card ≤ t ∨ Cset = Finset.univ) :
    let port := maliciousGMWWordOfDolevStrongRealNetPort 3 1 1
    let D := dummyAdversary 3 (DSRealQ 3 1) (DSRealR 3 1)
    let π := maliciousGMWWordProtocolOfDolevStrong 3 t 1 1 dsAndOrCircuit₃
    let F := (fsfe (MPC.circuitFunctionality 3 1 1 dsAndOrCircuit₃)).toProtocol
    let S := maliciousGMWWordSimOfDolevStrong 3 t 1 1 dsAndOrCircuit₃
    (maliciousGMWAuthTarget 3 1 1 (DSRealQ 3 1) (DSRealR 3 1)).Tests
      (sfePartyPort 3 1 1) port S Cset dsNetPollEnv₃ ∧
    (maliciousGMWAuthTarget 3 1 1 (DSRealQ 3 1) (DSRealR 3 1)).Tests
      (sfePartyPort 3 1 1) port (compSim S D) Cset dsNetPollEnv₃ ∧
    (maliciousGMWAuthExecCutTarget 3 1 1 dsAndOrCircuit₃ port).Tests (sfePartyPort 3 1 1) port S
      Cset dsNetPollEnv₃ ∧
    (maliciousGMWAuthExecCutTarget 3 1 1 dsAndOrCircuit₃ port).Tests (sfePartyPort 3 1 1) port
      (compSim S D) Cset dsNetPollEnv₃ ∧
    Computational.ExecCap (sfePartyPort 3 1 1) (maliciousGMWWordOfDolevStrongNetPort 3) port
      π D Cset dsNetPollEnv₃ ∧
    IsPPT encBool (fun κ z => exec F S Cset dsNetPollEnv₃ κ z) ∧
    IsPPT encBool (fun κ z => exec F (compSim S D) Cset dsNetPollEnv₃ κ z) ∧
    IsPPT encBool (fun κ z => exec π D Cset dsNetPollEnv₃ κ z) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec π D Cset dsNetPollEnv₃) dsUnaryDraw κ)
      (Computational.sampled (exec F S Cset dsNetPollEnv₃) dsUnaryDraw κ)) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec π D Cset dsNetPollEnv₃) dsUnaryDraw κ)
      (Computational.sampled (exec F (compSim S D) Cset dsNetPollEnv₃) dsUnaryDraw κ)) := by
  intro port D π F S
  have hD : (maliciousGMWWordOfDolevStrongThresholdSource 3 t 1 1 port).Eligible port D :=
    maliciousGMWWordOfDolevStrongThresholdSource_eligible_dummy 3 t 1 1
  have hDE : (maliciousGMWWordOfDolevStrongExecCutThresholdSource 3 t 1 1 port).Eligible port D :=
    hD
  have hZ : (maliciousGMWWordOfDolevStrongExecCutThresholdSource 3 t 1 1 port).Tests
      (sfePartyPort 3 1 1) port D Cset dsNetPollEnv₃ :=
    ⟨dsNetPollEnv₃_isPPT, hC, dsNetPollEnv₃_cost⟩
  have hdu := maliciousGMWWordOfDolevStrongDummyWitness_of_syncBarrier_of_card_le
    3 t 1 1 dsAndOrCircuit₃
  have hgu := maliciousGMWWordOfDolevStrongWitness_of_syncBarrier_of_card_le
    3 t 1 1 dsAndOrCircuit₃ port hD
  have hd := maliciousGMWWordOfDolevStrong_execCut_dummy_witness_of_syncBarrier_of_card_le
    3 t 1 1 dsAndOrCircuit₃
  have ha := maliciousGMWWordOfDolevStrong_execCut_admissible_witness_of_syncBarrier_of_card_le
    3 t 1 1 dsAndOrCircuit₃ port hDE
  exact ⟨hdu.carry Cset dsNetPollEnv₃ ⟨dsNetPollEnv₃_isPPT, hC⟩,
    hgu.carry Cset dsNetPollEnv₃ ⟨dsNetPollEnv₃_isPPT, hC⟩,
    hd.carry Cset dsNetPollEnv₃ hZ, ha.carry Cset dsNetPollEnv₃ hZ,
    execCap_maliciousGMWWordProtocolOfDolevStrong_of_cost 3 t 1 1 dsAndOrCircuit₃
      hD.1 hD.2.requestCostBounded Cset dsNetPollEnv₃ dsNetPollEnv₃_cost,
    hd.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex (sfeInputPort 1 1))
      (fsfe_circuitFunctionality_isPPT_of_fixedFinite 3 1 1 dsAndOrCircuit₃).toProtocol hZ,
    isPPT_ideal_exec_maliciousGMWWordOfDolevStrong_of_cost 3 t 1 1 dsAndOrCircuit₃
      hD.1 hD.2.requestCostBounded Cset dsNetPollEnv₃_isPPT dsNetPollEnv₃_cost,
    isPPT_real_exec_maliciousGMWWordOfDolevStrong_of_cost 3 t 1 1 dsAndOrCircuit₃
      hD.1 hD.2.requestCostBounded Cset dsNetPollEnv₃_isPPT dsNetPollEnv₃_cost,
    hd.close Cset dsNetPollEnv₃ hZ dsUnaryDraw dsUnaryDraw_isPPTOn,
    ha.close Cset dsNetPollEnv₃ hZ dsUnaryDraw dsUnaryDraw_isPPTOn⟩

/-- Shared concrete `RuntimeBudget` non-vacuity closeout at `n = 3` on `dsAndOrCircuit₃`,
exercising the dummy, general, and `Profile.execCut` concrete witnesses with a polynomial budget
schedule and sampled-advantage bounds at `κ = 20`. -/
private theorem dsConcreteCloseout₃ (t : ℕ) (Cset : Finset (Fin 3))
    (hC : Cset.card ≤ t ∨ Cset = Finset.univ) :
    let port := maliciousGMWWordOfDolevStrongRealNetPort 3 1 1
    let D := dummyAdversary 3 (DSRealQ 3 1) (DSRealR 3 1)
    let π := maliciousGMWWordProtocolOfDolevStrong 3 t 1 1 dsAndOrCircuit₃
    let F := (fsfe (MPC.circuitFunctionality 3 1 1 dsAndOrCircuit₃)).toProtocol
    let S := maliciousGMWWordSimOfDolevStrong 3 t 1 1 dsAndOrCircuit₃
    ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, (maliciousGMWWordOfDolevStrongExecCutThresholdRuntimeSource 3 t 1 1 port).tester
        κ (budget κ) D Cset dsNetPollEnv₃ dsUnaryDraw) ∧
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort 3 1 1) port
        (maliciousGMWAuthTarget 3 1 1 (DSRealQ 3 1) (DSRealR 3 1)) (fun _ => 0)).tester
          20 (budget 20) (compSim S D) Cset dsNetPollEnv₃ dsUnaryDraw ∧
      Game.advantage
        (Computational.sampled (exec π D Cset dsNetPollEnv₃) dsUnaryDraw 20)
        (Computational.sampled (exec F S Cset dsNetPollEnv₃) dsUnaryDraw 20) ≤
          authGMWWordErr 3 (gmwCap 3 1 1 dsAndOrCircuit₃) 20 ∧
      Game.advantage
        (Computational.sampled (exec π D Cset dsNetPollEnv₃) dsUnaryDraw 20)
        (Computational.sampled (exec F (compSim S D) Cset dsNetPollEnv₃) dsUnaryDraw 20) ≤
          authGMWWordErr 3 (gmwCap 3 1 1 dsAndOrCircuit₃) 20 := by
  intro port D π F S
  have hD : (maliciousGMWWordOfDolevStrongThresholdSource 3 t 1 1 port).Eligible port D :=
    maliciousGMWWordOfDolevStrongThresholdSource_eligible_dummy 3 t 1 1
  have hdc := maliciousGMWWordOfDolevStrong_dummy_concreteWitness_of_syncBarrier_of_card_le
    3 t 1 1 dsAndOrCircuit₃
  have hgc := maliciousGMWWordOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le
    3 t 1 1 dsAndOrCircuit₃ port hD
  have hec := maliciousGMWWordOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le
    3 t 1 1 dsAndOrCircuit₃ port hD
  obtain ⟨budget, hbudget, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule dsNetPollEnv₃_isPPT dsUnaryDraw_isPPTOn
      (fun _ => 0) (.const 0)
  have htu : (maliciousGMWWordOfDolevStrongThresholdRuntimeSource 3 t 1 1 port).tester
      20 (budget 20) D Cset dsNetPollEnv₃ dsUnaryDraw := ⟨hC, Nat.zero_le _, hrun 20⟩
  have hte : ∀ κ, (maliciousGMWWordOfDolevStrongExecCutThresholdRuntimeSource 3 t 1 1 port).tester
      κ (budget κ) D Cset dsNetPollEnv₃ dsUnaryDraw :=
    fun κ => ⟨⟨hC, dsNetPollEnv₃_cost⟩, Nat.zero_le _, hrun κ⟩
  exact ⟨budget, hbudget, hte,
    hgc.carry 20 (budget 20) Cset dsNetPollEnv₃ dsUnaryDraw htu,
    hdc.bound 20 (budget 20) Cset dsNetPollEnv₃ dsUnaryDraw htu,
    hec.bound 20 (budget 20) Cset dsNetPollEnv₃ dsUnaryDraw (hte 20)⟩

-- 5. Instantiate `dsCloseout₃` and `dsConcreteCloseout₃` at `t = 1` (`∅`, `{0}`, `Finset.univ`)
-- and `t = 2` (all 8 corruption sets).
private example :=
  And.intro (dsCloseout₃ 1 ∅ (.inl (by decide))) <|
    And.intro (dsCloseout₃ 1 {0} (.inl (by decide))) <|
      And.intro (dsCloseout₃ 1 Finset.univ (.inr rfl)) <|
        And.intro (dsConcreteCloseout₃ 1 ∅ (.inl (by decide))) <|
          And.intro (dsConcreteCloseout₃ 1 {0} (.inl (by decide)))
            (dsConcreteCloseout₃ 1 Finset.univ (.inr rfl))

private example (Cset : Finset (Fin 3)) :=
  And.intro (dsCloseout₃ 2 Cset (card_le_pred_or_eq_univ Cset))
    (dsConcreteCloseout₃ 2 Cset (card_le_pred_or_eq_univ Cset))

-- 6. Threshold-`t` rejection, zero-state `RuntimeBudget` rejection, threshold-free `ExecCap` /
-- closed `IsPPT` at `Cset = {0, 1}` for `t = 1`, and arbitrary (non-PPT-assumed) pure environment
-- for real-side `ExecCap`, plus real-protocol `PMF.pure false` evaluation at `Cset = ∅`.
private example (b : Computational.RuntimeBudget) (f : ℕ → List Bool → Bool)
    (κ : ℕ) (z : List Bool) :
    let p₃ := maliciousGMWWordOfDolevStrongRealNetPort 3 1 1
    let p₂ := maliciousGMWWordOfDolevStrongRealNetPort 2 1 1
    let D₃ := dummyAdversary 3 (DSRealQ 3 1) (DSRealR 3 1)
    let D₂ := dummyAdversary 2 (DSRealQ 2 1) (DSRealR 2 1)
    let Zpure : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (DSRealQ 3 1) (DSRealR 3 1) := fun k w => pure (f k w)
    ¬ (maliciousGMWWordOfDolevStrongThresholdSource 3 1 1 1 p₃).Tests (sfePartyPort 3 1 1) p₃
        D₃ {0, 1} dsNetPollEnv₃ ∧
    ¬ (maliciousGMWWordOfDolevStrongExecCutThresholdSource 3 1 1 1 p₃).Tests (sfePartyPort 3 1 1)
        p₃ D₃ {0, 1} dsNetPollEnv₃ ∧
    ¬ (maliciousGMWWordOfDolevStrongThresholdRuntimeSource 3 1 1 1 p₃).tester 20 b
        D₃ {0, 1} dsNetPollEnv₃ dsUnaryDraw ∧
    ¬ (maliciousGMWWordOfDolevStrongExecCutThresholdRuntimeSource 3 1 1 1 p₃).tester 20 b
        D₃ {0, 1} dsNetPollEnv₃ dsUnaryDraw ∧
    ¬ (maliciousGMWWordOfDolevStrongThresholdSource 2 0 1 1 p₂).Tests (sfePartyPort 2 1 1) p₂
        D₂ {0} (dsPollOnceEnv 2 1) ∧
    ¬ (maliciousGMWWordOfDolevStrongExecCutThresholdRuntimeSource 3 1 1 1 p₃).tester 0
        ⟨{ tapes := 1, states := 0, steps := 1 }, { tapes := 1, states := 1, steps := 1 }, 0, 0⟩
        D₃ {0} dsNetPollEnv₃ dsUnaryDraw ∧
    ¬ (maliciousGMWWordOfDolevStrongThresholdRuntimeSource 3 1 1 1 p₃).tester 0
        ⟨{ tapes := 1, states := 1, steps := 1 }, { tapes := 1, states := 0, steps := 1 }, 0, 0⟩
        D₃ {0} dsNetPollEnv₃ dsUnaryDraw ∧
    Computational.ExecCap (sfePartyPort 3 1 1) (maliciousGMWWordOfDolevStrongNetPort 3) p₃
        dsProto₃ D₃ {0, 1} Zpure ∧
    IsPPT encBool (fun k w => exec dsProto₃ D₃ {0, 1} dsNetPollEnv₃ k w) ∧
    (exec dsProto₃ D₃ ∅ (dsPollOnceEnv 3 0) κ z).eval = PMF.pure false := by
  intro p₃ p₂ D₃ D₂ Zpure
  have hD₃ := maliciousGMWWordOfDolevStrongThresholdSource_eligible_dummy 3 1 1 1
  have hbad₃ : ¬ (({0, 1} : Finset (Fin 3)).card ≤ 1 ∨
      ({0, 1} : Finset (Fin 3)) = Finset.univ) := by decide
  have hbad₂ : ¬ (({0} : Finset (Fin 2)).card ≤ 0 ∨
      ({0} : Finset (Fin 2)) = Finset.univ) := by decide
  exact ⟨fun h => hbad₃ h.2, fun h => hbad₃ h.2.1, fun h => hbad₃ h.1, fun h => hbad₃ h.1.1,
    fun h => hbad₂ h.2,
    fun ⟨_, _, hr, _⟩ => Computational.not_withinEnvControlTime_zero_states hr,
    fun ⟨_, _, _, hs, _⟩ => Computational.not_withinSamplerControlTime_zero_states hs,
    execCap_maliciousGMWWordProtocolOfDolevStrong_of_cost 3 1 1 1 dsAndOrCircuit₃
      hD₃.1 hD₃.2.requestCostBounded {0, 1} Zpure
      ⟨fun _ => 0, .const 0, fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩,
    isPPT_real_exec_maliciousGMWWordOfDolevStrong_of_cost 3 1 1 1 dsAndOrCircuit₃
      hD₃.1 hD₃.2.requestCostBounded {0, 1} dsNetPollEnv₃_isPPT dsNetPollEnv₃_cost,
    (eval_exec_maliciousGMWWordOfDolevStrong_eq_of_empty_or_univ 3 1 1 1 dsAndOrCircuit₃
      D₃ (.inl rfl) (dsPollOnceEnv 3 0) κ z).trans
      (eval_dsPollOnce_fsfe 3 dsAndOrCircuit₃ ∅ (by decide) (compSim dsSim₃ D₃) κ z)⟩

-- 7. Non-steady adversary (`dsStashAdv`) + genuinely `(κ, z)`-scaling environment
-- (`dsScalingMsgEnv`) at `n = 3` (all `Cset`, including above-threshold `{0, 1}` at `t = 1`) and
-- `n = 1` (`t = 0`, all `Cset`).
private theorem dsStash_accepted (n t : ℕ) [NeZero n]
    (C : Circuits.Circuit Circuits.Boolean.signature (n * 1) (n * 1))
    (Cset : Finset (Fin n)) (M : ℕ) :
    let port := maliciousGMWWordOfDolevStrongRealNetPort n 1 1
    let A : ExecAdversary n (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (Unit ⊕ AuthGMWOfDolevStrongRealQ n) (Unit ⊕ AuthGMWOfDolevStrongRealR n)
        (List Bool) (List Bool) :=
      dsStashAdv port (dsSlot0BroadcastQuery n)
    ¬ SteadyAdversaryAdmissible port dsBitsPort A ∧
    ¬ (maliciousGMWWordOfDolevStrongThresholdSource n t 1 1 dsBitsPort).Eligible dsBitsPort A ∧
    ¬ (maliciousGMWWordOfDolevStrongExecCutThresholdSource n t 1 1 dsBitsPort).Eligible
        dsBitsPort A ∧
    (¬ ∀ κ, OracleComp.IsCostBounded
      (WordInterface.exec (sfePartyPort n 1 1) dsBitsPort).requestCost
      (dsScalingMsgEnv n κ []) M) ∧
    (¬ ∀ z, OracleComp.IsCostBounded
      (WordInterface.exec (sfePartyPort n 1 1) dsBitsPort).requestCost
      (dsScalingMsgEnv n 0 z) M) ∧
    Computational.ExecCap (sfePartyPort n 1 1) (maliciousGMWWordOfDolevStrongNetPort n) dsBitsPort
      (maliciousGMWWordProtocolOfDolevStrong n t 1 1 C) A Cset (dsScalingMsgEnv n) ∧
    IsPPT encBool (fun κ z => exec (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol
      (compSim (maliciousGMWWordSimOfDolevStrong n t 1 1 C) A) Cset (dsScalingMsgEnv n) κ z) ∧
    IsPPT encBool (fun κ z => exec (maliciousGMWWordProtocolOfDolevStrong n t 1 1 C) A Cset
      (dsScalingMsgEnv n) κ z) := by
  intro port A
  have hnot : ¬ SteadyAdversaryAdmissible port dsBitsPort A :=
    not_steady_dsStashAdv port _ (dsDeliveredReply_injective n)
  have hA : A.IsPPT port dsBitsPort := dsStashAdv_isPPT port _
  have hAcost : AdversaryRequestCostBounded port dsBitsPort A := dsStashAdv_cost port _
  have hZ := dsScalingMsgEnv_isPPT n
  have hcost := dsScalingMsgEnv_cost n
  have hscale := not_const_cost_dsScalingMsgEnv n M
  exact ⟨hnot, fun h => hnot h.2, fun h => hnot h.2, hscale.1, hscale.2,
    execCap_maliciousGMWWordProtocolOfDolevStrong_of_cost n t 1 1 C hA hAcost Cset _ hcost,
    isPPT_ideal_exec_maliciousGMWWordOfDolevStrong_of_cost n t 1 1 C hA hAcost Cset hZ hcost,
    isPPT_real_exec_maliciousGMWWordOfDolevStrong_of_cost n t 1 1 C hA hAcost Cset hZ hcost⟩

private example (Cset : Finset (Fin 3)) (M : ℕ) :=
  dsStash_accepted 3 1 dsAndOrCircuit₃ Cset M

private example (Cset : Finset (Fin 1)) (M : ℕ) :=
  dsStash_accepted 1 0 dsIdAndCircuit₁ Cset M

-- 8. Premature-output protocol refutation: `dsPrematureSFE 3` is distinguished from `fsfe` with
-- advantage `1` at `n = 3, t = 1, Cset = {0}` against every simulator, refuting both uncapped and
-- `Profile.execCut` concrete and asymptotic emulation.
private example :
    let port := maliciousGMWWordOfDolevStrongRealNetPort 3 1 1
    let F := (fsfe (MPC.circuitFunctionality 3 1 1 dsAndOrCircuit₃)).toProtocol
    ¬ Computational.EmulatesOn (sfePartyPort 3 1 1) port
        (maliciousGMWWordOfDolevStrongThresholdSource 3 1 1 1 port)
        (maliciousGMWAuthTarget 3 1 1 _ _) (dsPrematureSFE 3) F ∧
    ¬ Computational.EmulatesOn (sfePartyPort 3 1 1) port
        (maliciousGMWWordOfDolevStrongExecCutThresholdSource 3 1 1 1 port)
        (maliciousGMWAuthExecCutTarget 3 1 1 dsAndOrCircuit₃ port) (dsPrematureSFE 3) F ∧
    ¬ Computational.ConcreteEmulates
        (maliciousGMWWordOfDolevStrongThresholdRuntimeSource 3 1 1 1 port)
        (Computational.ConcreteProfile.ofRuntime (sfePartyPort 3 1 1) port
          (maliciousGMWAuthTarget 3 1 1 _ _) (fun _ => 0))
        (dsPrematureSFE 3) F (fun _ r => r)
        (fun κ _ => authGMWWordErr 3 (gmwCap 3 1 1 dsAndOrCircuit₃) κ) ∧
    ¬ Computational.ConcreteEmulates
        (maliciousGMWWordOfDolevStrongExecCutThresholdRuntimeSource 3 1 1 1 port)
        (Computational.ConcreteProfile.ofRuntime (sfePartyPort 3 1 1) port
          (maliciousGMWAuthExecCutTarget 3 1 1 dsAndOrCircuit₃ port) (fun _ => 0))
        (dsPrematureSFE 3) F (fun _ r => r)
        (fun κ _ => authGMWWordErr 3 (gmwCap 3 1 1 dsAndOrCircuit₃) κ) := by
  intro port F
  have h1 : (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
  have hC : ({0} : Finset (Fin 3)).card ≤ 1 ∨ ({0} : Finset (Fin 3)) = Finset.univ :=
    .inl (by decide)
  have hD := maliciousGMWWordOfDolevStrongThresholdSource_eligible_dummy 3 1 1 1
  have hZ := dsPollOnceEnv_isPPT 3 1 port
  have hcost := dsPollOnceEnv_cost 3 1 port
  have hforge (κ : ℕ) (z : List Bool) :
      (exec (dsPrematureSFE 3) (dummyAdversary 3 _ _) {0} (dsPollOnceEnv 3 1) κ z).eval =
        PMF.pure true := by
    let MF := corruptRouter ({0} : Finset (Fin 3)) (dsPrematureSFE 3 κ {0})
    let u₀ : MF.State := ()
    have hs : (MF.handle (.inl (1, .query))).run u₀ =
        pure (some (.output fun _ => true), u₀) :=
      congrFun (congrArg StateT.run
        (corruptRouter_handle_inl_of_notMem {0} (dsPrematureSFE 3 κ {0}) h1 .query)) ()
    rw [exec_dummyAdversary]
    change (MF.run (dsPollOnceEnv 3 1 κ z)).eval = _
    rw [Machine.eval_run_eq_bind_closeEval,
      show MF.init.eval = PMF.pure u₀ from ProbComp.eval_pure _, PMF.pure_bind]
    dsimp only [dsPollOnceEnv, queryParty]
    rw [Machine.runFrom_bind, Machine.runFrom_query, hs, pure_bind, Machine.runFrom_pure,
      Machine.closeEval_pure, PMF.pure_map]
    rfl
  have hadv (S : ExecAdversary 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor 3) (SFEBackdoorReply 3) (DSRealQ 3 1) (DSRealR 3 1)) (κ : ℕ) :
      Game.advantage
        (Computational.sampled
          (exec (dsPrematureSFE 3) (dummyAdversary 3 _ _) {0} (dsPollOnceEnv 3 1)) dsUnaryDraw κ)
        (Computational.sampled (exec F S {0} (dsPollOnceEnv 3 1)) dsUnaryDraw κ) = 1 := by
    simp only [Computational.sampled, dsUnaryDraw, ProbComp.eval_pure, PMF.pure_bind,
      hforge, F, eval_dsPollOnce_fsfe 3 dsAndOrCircuit₃ {0} h1 S]
    simp [Game.advantage, Game.succProbability]
  obtain ⟨budget, _, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ dsUnaryDraw_isPPTOn (fun _ => 0) (.const 0)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, w⟩ := h _ hD
    exact not_negligible_const one_ne_zero (negligible_of_le
      (w.close {0} _ ⟨hZ, hC⟩ dsUnaryDraw dsUnaryDraw_isPPTOn) fun κ => (hadv S κ).ge)
  · obtain ⟨S, w⟩ := h _ hD
    exact not_negligible_const one_ne_zero (negligible_of_le
      (w.close {0} _ ⟨hZ, hC, hcost⟩ dsUnaryDraw dsUnaryDraw_isPPTOn) fun κ => (hadv S κ).ge)
  · obtain ⟨S, w⟩ := h _ hD
    have hle := w.bound 20 (budget 20) {0} _ dsUnaryDraw ⟨hC, Nat.zero_le _, hrun 20⟩
    rw [hadv S 20] at hle
    exact not_lt_of_ge hle dsErr₃_bounds.2.2
  · obtain ⟨S, w⟩ := h _ hD
    have hle := w.bound 20 (budget 20) {0} _ dsUnaryDraw ⟨⟨hC, hcost⟩, Nat.zero_le _, hrun 20⟩
    rw [hadv S 20] at hle
    exact not_lt_of_ge hle dsErr₃_bounds.2.2

-- 9. Negative `#10521` echo-doubling separation at `n = 3` (`t = 1` and `t = 2`) and `n = 1`
-- (`t = 0`): `dsDoublingAdv` + `dsFeedbackEnv` is admitted by the uncapped source and target with
-- an uncapped `Witness`, yet fails real-side `ExecCap`, ideal-side `AdversaryCap`/`ExecCap`, and
-- both hardened profiles, and admits no `Witness` from the uncapped source into `execCut`.
private theorem dsEchoDoubling_separation (n t : ℕ) [NeZero n]
    (C : Circuits.Circuit Circuits.Boolean.signature (n * 1) (n * 1))
    (Cset : Finset (Fin n)) (hC : Cset.card ≤ t ∨ Cset = Finset.univ) :
    let π := maliciousGMWWordProtocolOfDolevStrong n t 1 1 C
    let F := (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol
    let S := compSim (maliciousGMWWordSimOfDolevStrong n t 1 1 C) dsDoublingAdv
    (maliciousGMWWordOfDolevStrongExecCutThresholdSource n t 1 1 dsBitsPort).Eligible dsBitsPort
        dsDoublingAdv ∧
    (maliciousGMWWordOfDolevStrongThresholdSource n t 1 1 dsBitsPort).Tests (sfePartyPort n 1 1)
        dsBitsPort dsDoublingAdv Cset dsFeedbackEnv ∧
    Computational.Witness (sfePartyPort n 1 1) dsBitsPort
        (maliciousGMWWordOfDolevStrongThresholdSource n t 1 1 dsBitsPort)
        (maliciousGMWAuthTarget n 1 1 (List Bool) (List Bool)) π F dsDoublingAdv S ∧
    S.IsPPT (gmwAuthIdealNetPort n 1 1) dsBitsPort ∧
    (maliciousGMWAuthTarget n 1 1 (List Bool) (List Bool)).Tests (sfePartyPort n 1 1) dsBitsPort
        S Cset dsFeedbackEnv ∧
    ¬ Computational.ExecCap (sfePartyPort n 1 1) (maliciousGMWWordOfDolevStrongNetPort n)
        dsBitsPort π dsDoublingAdv Cset dsFeedbackEnv ∧
    ¬ Computational.AdversaryCap (sfePartyPort n 1 1) (gmwAuthIdealNetPort n 1 1) dsBitsPort
        S Cset dsFeedbackEnv ∧
    ¬ Computational.ExecCap (sfePartyPort n 1 1) (sfeBackPort n) dsBitsPort
        F S Cset dsFeedbackEnv ∧
    ¬ (maliciousGMWAuthExecCutTarget n 1 1 C dsBitsPort).Tests (sfePartyPort n 1 1) dsBitsPort
        S Cset dsFeedbackEnv ∧
    ¬ (maliciousGMWWordOfDolevStrongExecCutThresholdSource n t 1 1 dsBitsPort).Tests
        (sfePartyPort n 1 1) dsBitsPort dsDoublingAdv Cset dsFeedbackEnv ∧
    ¬ Nonempty (Computational.Witness (sfePartyPort n 1 1) dsBitsPort
        (maliciousGMWWordOfDolevStrongThresholdSource n t 1 1 dsBitsPort)
        (maliciousGMWAuthExecCutTarget n 1 1 C dsBitsPort) π F dsDoublingAdv S) := by
  intro π F S
  have hA : (maliciousGMWWordOfDolevStrongExecCutThresholdSource n t 1 1 dsBitsPort).Eligible
      dsBitsPort dsDoublingAdv := ⟨dsDoublingAdv_isPPT, dsDoublingAdv_steady⟩
  have hUncappedZ : (maliciousGMWWordOfDolevStrongThresholdSource n t 1 1 dsBitsPort).Tests
      (sfePartyPort n 1 1) dsBitsPort dsDoublingAdv Cset dsFeedbackEnv :=
    ⟨dsFeedbackEnv_isPPT, hC⟩
  have hnoReal : ¬ Computational.AdversaryCap (sfePartyPort n 1 1)
      (maliciousGMWWordOfDolevStrongRealNetPort n 1 1) dsBitsPort dsDoublingAdv Cset
      dsFeedbackEnv :=
    not_adversaryCap_dsFeedbackEnv Cset fun _ _ s => ⟨s, rfl⟩
  have hnoIdeal : ¬ Computational.AdversaryCap (sfePartyPort n 1 1) (gmwAuthIdealNetPort n 1 1)
      dsBitsPort S Cset dsFeedbackEnv :=
    not_adversaryCap_dsFeedbackEnv Cset fun _ _ s => ⟨s, by
      simp only [S, compSim, Machine.comp, dsDoublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩
  have hrej : ¬ (maliciousGMWAuthExecCutTarget n 1 1 C dsBitsPort).Tests
      (sfePartyPort n 1 1) dsBitsPort S Cset dsFeedbackEnv := fun h => hnoIdeal h.2.1
  exact ⟨hA, hUncappedZ,
    maliciousGMWWordOfDolevStrongWitness_of_syncBarrier_of_card_le n t 1 1 C dsBitsPort hA,
    isPPT_compSim_maliciousGMWWordSimOfDolevStrong_of_fixedFinite n t 1 1 C hA.2,
    ⟨dsFeedbackEnv_isPPT, trivial⟩, fun h => hnoReal h.1, hnoIdeal, fun h => hnoIdeal h.1, hrej,
    fun h => hrej
      ((maliciousGMWWordOfDolevStrong_execCut_admissible_witness_of_syncBarrier_of_card_le
        n t 1 1 C dsBitsPort hA).carry Cset dsFeedbackEnv h),
    fun ⟨w⟩ => hrej (w.carry Cset dsFeedbackEnv hUncappedZ)⟩

private example (Cset : Finset (Fin 3)) :=
  And.intro (dsEchoDoubling_separation 3 1 dsAndOrCircuit₃ {0} (.inl (by decide)))
    (dsEchoDoubling_separation 3 2 dsAndOrCircuit₃ Cset (card_le_pred_or_eq_univ Cset))

private example (Cset : Finset (Fin 1)) :=
  dsEchoDoubling_separation 1 0 dsIdAndCircuit₁ Cset (card_le_pred_or_eq_univ Cset)

end CslibFrontierTests.Crypto.UCMaliciousGMWWordOfDolevStrong

end MaliciousGMWWordOfDolevStrongTests
