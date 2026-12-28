/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordOfHCom2OTExecCut
import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.DummyAdversaryConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Languages.Probabilistic.Oracle
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the dummy adversary

The one-party functionality `bitFunc b` answers every input with `b`; the environment `askParty`
asks party `0` once. Against the dummy adversary, every simulator loses with certainty when
`bitFunc true` is compared with `bitFunc false` (`advantage_dummy_bitFunc`), so the dummy-adversary
notion is not vacuous (`not_emulatesDummyWithin_bitFunc`). The dummy adversary simulates itself
with zero error (`emulatesDummyWithin_refl`), and completeness of the dummy adversary turns this
into concrete emulation whose simulator for an adversary `A` is `compSim (dummyAdversary 1 _ _) A`
(`emulatesWithin_of_dummy`). Absorbing an adversary into an environment is checked on an explicit
adversary that relays one environment query as two network queries (`relay`).

In `CslibFrontier.Crypto.Protocols.UC.DummyAdversaryConcrete`, the concrete bridges
(`emulatesBlackBoxWithin_to_game`, `emulatesDummy_of_game`) are exercised on `bitFunc b`, and the
threshold protocol `netThreshProto 6` vs `falseStepProto` checks the sharp multiplicative
call-budget boundary (`multiplicative_call_budget_sharpness`): a `6`-call dummy-adversary test
(`dummyPollEnv 5`) sees advantage `0` for every corruption set `C`, the dummy bound plugs directly
into `compSim_indistinguishableWithin`, and the `3`-bounded adversary `repeatNetAdv 3` with the
`3`-call environment `stepAndPollEnv 2` (and its `19`-call absorbed dummy test via
`ucWithinCalls_ucAbsorbTest`) achieves advantage `1`, refuting `1 / 2`-indistinguishability
against every simulator.
-/

namespace CslibFrontierTests.Crypto.UCDummyAdversary

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- The one-party functionality answering every input with the bit `b`. -/
def bitFunc (b : Bool) : IdealFunctionality 1 Unit Bool Unit Unit where
  State := Unit
  init _ _ := pure ()
  onInput _ _ := pure (some b)
  onBackdoor _ := pure ()

/-- Activate party `0` once and output whether it answered `true`. -/
def askParty {AdvQ AdvR : Type} : Environment 1 Unit Bool AdvQ AdvR := fun _ _ => do
  let r ← ProbOracleComp.query (spec := execSpec 1 Unit Bool AdvQ AdvR) (Sum.inl (0, ()))
  return decide (r = some true)

theorem askParty_polyBounded {AdvQ AdvR : Type} :
    (askParty : Environment 1 Unit Bool AdvQ AdvR).PolyBounded 1 := fun κ z => by
  rw [Polynomial.eval_one]
  simp only [askParty, bind_pure_comp, ProbOracleComp.query]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

/-- With no corruptions, the environment sees the functionality's bit, whatever the adversary. -/
theorem eval_exec_askParty (b : Bool) {AdvQ AdvR : Type}
    (S : ExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR) (κ : ℕ)
    (z : List Bool) : (exec (bitFunc b).toProtocol S ∅ askParty κ z).eval = PMF.pure b := by
  simp only [exec, Machine.run, Machine.link, askParty, execMachine, Machine.comp,
    Machine.closeProgram_bind, Machine.closeProgram_map, Machine.closeProgram_sample,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
  simp only [liftAdversary, Machine.liftRight, StateT.run, bitFunc, IdealFunctionality.toProtocol,
    StateT.run_pure, ProbOracleComp.sample_pure, corruptRouter, Finset.notMem_empty, ↓dreduceIte,
    bind_pure_comp, map_pure, Fin.isValue, StateT.lift, Machine.runFrom_map, Machine.runFrom_query,
    Prod.map_apply, id_eq, Machine.closeProgram_pure, ProbComp.eval_map]
  calc _ = PMF.map (Function.const _ b) _ := by congr 1 with a : 1; cases b <;> rfl
    _ = PMF.pure b := PMF.map_const _ _

/-- Every simulator of the dummy adversary loses with certainty. -/
theorem advantage_dummy_bitFunc
    (S : Adversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) (RoutedNetQ 1 Unit Unit)
      (RoutedNetR Bool Unit)) (κ : ℕ) (z : List Bool) :
    advantage (bitFunc true).toProtocol (bitFunc false).toProtocol (dummyAdversary 1 _ _) S ∅
      askParty κ z = 1 := by
  rw [advantage, eval_exec_askParty, eval_exec_askParty, Game.advantage_pure_false]
  simp [Game.succProbability, PMF.pure_apply]

/-- The dummy-adversary notion is not vacuous. -/
theorem not_emulatesDummyWithin_bitFunc (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0)
    (hε : ε 1 0 < 1) :
    ¬ EmulatesDummyWithin (bitFunc true).toProtocol (bitFunc false).toProtocol pD ε := by
  rintro ⟨S, -, hadv⟩
  have := hadv ∅ askParty 1 askParty_polyBounded 0 []
  rw [advantage_dummy_bitFunc] at this
  exact absurd hε (not_lt.mpr this)

/-- The black-box emulation notion is not vacuous. -/
theorem not_emulatesBlackBoxWithin_bitFunc (pD : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (hε : ε 1 1 0 < 1) :
    ¬ EmulatesBlackBoxWithin (bitFunc true).toProtocol (bitFunc false).toProtocol pD ε :=
  fun h => not_emulatesDummyWithin_bitFunc pD (fun pZ => ε 1 pZ) hε h.emulatesDummyWithin

/-- The dummy adversary simulates itself with zero error. -/
theorem emulatesDummyWithin_refl (b : Bool) :
    EmulatesDummyWithin (bitFunc b).toProtocol (bitFunc b).toProtocol 1 (fun _ _ => 0) :=
  ⟨dummyAdversary 1 _ _, dummyAdversary_polyBounded 1 _ _, fun _ _ _ _ _ _ => by simp⟩

/-- Completeness of the dummy adversary turns self-simulation into concrete emulation. -/
theorem emulatesWithin_of_dummy (b : Bool) :
    EmulatesWithin (bitFunc b).toProtocol (bitFunc b).toProtocol
      (Polynomial.X * (1 + 1) + 1) (fun _ _ _ => 0) :=
  (emulatesDummyWithin_refl b).emulatesWithin

/-- Completeness with negligible error: the dummy adversary simulating itself gives emulation. -/
example (b : Bool) : Realizes (bitFunc b).toProtocol (bitFunc b) :=
  (emulates_iff_emulatesDummy _ _).mpr
    ⟨dummyAdversary 1 _ _, 1, dummyAdversary_polyBounded 1 _ _,
      fun _ => ⟨fun _ => 0, negligible_zero, fun _ _ _ _ _ => by simp⟩⟩

/-- The absorbed budget is explicit: an environment with budget `1` absorbing an adversary with
budget `2` makes at most `7` calls. -/
example (κ : ℕ) : (absorbPoly 1 2).eval κ = 7 := by simp

/-- An error depending on the environment budget passes through completeness at the absorbed
budget, which is monotone in the adversary's budget, as concrete transitivity requires. -/
example {pZ p p' : Polynomial ℕ} (κ : ℕ) (h : ∀ κ', p.eval κ' ≤ p'.eval κ') :
    (absorbPoly pZ p).eval κ ≤ (absorbPoly pZ p').eval κ :=
  eval_absorbPoly_mono le_rfl (h κ)

/-- An adversary relaying each environment query to the network twice and returning the second
reply. -/
def relay : Adversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) (RoutedNetQ 1 Unit Unit)
    (RoutedNetR Bool Unit) := fun _ _ => {
  State := Unit
  init := pure ()
  handle q := StateT.lift do
    let _ ← ProbOracleComp.query (spec := netSpec _ (RoutedNetR Bool Unit)) q
    ProbOracleComp.query (spec := netSpec _ (RoutedNetR Bool Unit)) q }

/-- The relay's network port. -/
abbrev relayNet : RoutedNetQ 1 Unit Unit → Type := netSpec _ (RoutedNetR Bool Unit)

theorem relay_polyBounded : relay.PolyBounded 2 := fun κ C => by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rw [Polynomial.eval_ofNat]
  change OracleComp.IsQueryBounded ((do
    let _ ← ProbOracleComp.query (spec := relayNet) q
    ProbOracleComp.query (spec := relayNet) q) >>= fun a => pure (a, s)) 2
  exact (((OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.query _).bind
    fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Absorbing `relay` into `askParty` gives a budgeted environment for the dummy adversary, and the
execution with `relay` is the execution of the dummy adversary with the absorbed environment. -/
example (C : Finset (Fin 1)) (κ : ℕ) (z : List Bool) :
    (absorbAdversary C relay askParty).PolyBounded (absorbPoly 1 2) ∧
      exec (bitFunc true).toProtocol relay C askParty κ z =
        exec (bitFunc true).toProtocol (dummyAdversary 1 _ _) C (absorbAdversary C relay askParty)
          κ z :=
  ⟨absorbAdversary_polyBounded C relay_polyBounded askParty_polyBounded,
    exec_eq_exec_dummy _ _ _ _ _ _⟩

/-! ### Concrete bridges and multiplicative call-budget sharpness (`DummyAdversaryConcrete`) -/

/-- Exercise `emulatesBlackBoxWithin_to_game` and `emulatesDummy_of_game` on `bitFunc b`. -/
private theorem concrete_bridges_bitFunc (b : Bool) :
    (∃ S_D : Adversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
        (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit),
      (∀ κ C, (S_D κ C).IsBounded 1) ∧
        ∀ {AdvQ AdvR : Type} (A : ExecAdversary 1 Unit Bool Unit Unit AdvQ AdvR)
          {qA : ℕ → ℕ}, (∀ κ C, (A κ C).IsBounded (qA κ)) →
            Game.IndistinguishableWithin (ucGame (bitFunc b).toProtocol A)
              (ucGame (bitFunc b).toProtocol (compSim S_D A)) ucWithinCalls (fun _ _ => 0)) ∧
      EmulatesDummy (bitFunc b).toProtocol (bitFunc b).toProtocol := by
  refine ⟨?_, ?_⟩
  · simpa using emulatesBlackBoxWithin_to_game (emulatesDummyWithin_refl b).emulatesBlackBoxWithin
  · exact emulatesDummy_of_game (S_D := dummyAdversary 1 _ _) (qD := fun _ => 1)
      (ε := fun _ _ => 0) (.const 1) (fun _ _ => Machine.isBounded_id _)
      (fun _ _ _ _ => by simp [ucDummyGame, ucGame]) (fun _ => negligible_zero)

private def dummyPollEnv (m : ℕ) :
    Environment 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) :=
  fun _ _ => do
    repeatQuery (spec := execSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
      (.inr (.inr ())) m
    let out ← queryParty 0 ()
    pure (decide (out = some true))

private theorem dummyPollEnv_withinCalls (m κ : ℕ) (C : Finset (Fin 1)) (z : List Bool) :
    ucWithinCalls κ (m + 1) ⟨C, dummyPollEnv m, z⟩ := by
  dsimp only [ucWithinCalls, dummyPollEnv]
  refine (repeatQuery_isQueryBounded
    (spec := execSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
    (.inr (.inr ())) m).bind fun _ => ?_
  exact (OracleComp.IsCostBounded.query
    (spec := probOracleSpec (execSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)))
    (Sum.inr (Sum.inl (0, ())))).bind
    fun out => OracleComp.IsCostBounded.pure (decide (out = some true)) 0

/-- Concrete multiplicative `m * k` call-budget sharpness at `(m, k) = (2, 3)`: `netThreshProto 6`
and `falseStepProto` have `0` advantage under the `6`-call dummy-adversary test `dummyPollEnv 5`
for every corruption set `C` (and plug directly into `compSim_indistinguishableWithin`), while
`repeatNetAdv 3` and `stepAndPollEnv 2` (and its `19`-call absorbed dummy test) refute
`1 / 2`-indistinguishability against every simulator `S` and `S_D`. -/
private theorem multiplicative_call_budget_sharpness :
    (∀ C κ z, Game.advantage
        (ucDummyGame (netThreshProto 6) ⟨C, dummyPollEnv 5, z⟩ κ)
        (ucGame falseStepProto (dummyAdversary 1 _ _) ⟨C, dummyPollEnv 5, z⟩ κ) = 0) ∧
      Game.IndistinguishableWithin
        (ucGame (netThreshProto 6) (repeatNetAdv 3))
        (ucGame falseStepProto (compSim (dummyAdversary 1 _ _) (repeatNetAdv 3)))
        ucWithinCalls (fun _ qZ => if ucAbsorbBound qZ 3 ≤ 6 then 0 else 1) ∧
      (∀ S : ExecAdversary 1 Unit Bool Unit Unit Unit Unit,
        ¬ Game.IndistinguishableWithin (ucGame (netThreshProto 6) (repeatNetAdv 3))
            (ucGame falseStepProto S) ucWithinCalls (fun _ _ => 1 / 2)) ∧
      (∀ S_D : Adversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
          (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit),
        ¬ Game.IndistinguishableWithin (ucDummyGame (netThreshProto 6))
            (ucGame falseStepProto S_D) ucWithinCalls
            (fun _ qD => if qD ≤ 19 then 1 / 2 else 1)) := by
  refine ⟨fun C κ z => ?_, ?_, fun S => ?_, fun S_D => ?_⟩
  · have hZ := dummyPollEnv_withinCalls 5 κ C z
    have hle := netThreshProto_dummy_indistinguishableWithin 6 κ 6 ⟨C, dummyPollEnv 5, z⟩ hZ
    simpa using le_antisymm hle zero_le
  · exact (compSim_indistinguishableWithin
      (qD := fun _ => 1) (fun _ _ => Machine.isBounded_id _)
      (netThreshProto_dummy_indistinguishableWithin 6)
      (repeatNetAdv 3) (repeatNetAdv_isBounded 3)).2
  · refine Game.IndistinguishableWithin.not_of_lt 0 3 ⟨∅, stepAndPollEnv 2, []⟩
      (stepAndPollEnv_withinCalls 2 0 ∅ []) ?_
    have hAdv := advantage_netThreshProto_stepAndPoll_eq_one 2 3 S 0 []
    rw [show (2 * 3 : ℕ) = 6 from rfl] at hAdv
    dsimp only [ucGame]
    unfold advantage at hAdv
    rw [hAdv]
    norm_num
  · let baseTest : UCTest 1 Unit Bool Unit Unit := ⟨∅, stepAndPollEnv 2, []⟩
    let testAbs := ucAbsorbTest (repeatNetAdv 3) baseTest
    have hCalls : ucWithinCalls 0 19 testAbs := by
      simpa [testAbs, baseTest, ucAbsorbBound] using ucWithinCalls_ucAbsorbTest
        (test := baseTest) (repeatNetAdv_isBounded 3 0 ∅) (stepAndPollEnv_withinCalls 2 0 ∅ [])
    refine Game.IndistinguishableWithin.not_of_lt 0 19 testAbs hCalls ?_
    have hAdv := advantage_netThreshProto_stepAndPoll_eq_one 2 3
      (compSim S_D (repeatNetAdv 3)) 0 []
    rw [show (2 * 3 : ℕ) = 6 from rfl, advantage_compSim] at hAdv
    dsimp only [ucDummyGame, ucGame, testAbs, baseTest, ucAbsorbTest]
    unfold advantage at hAdv
    rw [hAdv]
    norm_num

end CslibFrontierTests.Crypto.UCDummyAdversary

/-! ### External tests for `HComMulWordOfHCom2OTExecCut` (#1212, #10521) -/

namespace CslibFrontierTests.Crypto.UCDummyAdversary.HComMulOfHCom2OTExecCutTests

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Computational
  Cslib.Probability Turing.MultiTapeTM
open Cslib.ForMathlib (eventually_mul_add_one_pow_lt_pow)
open scoped NNReal

private def bitsPort : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

private theorem computable_two_pow :
    ComputableInPolyTime (fun κ : ℕ => 2 ^ κ) encUnary encNat := by
  simpa only [encUnary_apply, List.length_replicate] using
    (ComputableInDegree.two_pow_length encUnary).computableInPolyTime

private theorem computable_hcomMulInput_commit {γ : Type} {encIn : γ ↪ List Bool}
    {id : γ → ℕ} {b : γ → Bool} (hid : ComputableInPolyTime id encIn encNat)
    (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x => HComMulInput.commit (id x) (b x)) encIn encHComMulInput := by
  have hpr := (hid.prod hb).encoding_comp
  exact (ComputableInPolyTime.bitsCons (.const false) hpr).of_enc_eq fun x => by
    rw [encHComMulInput_apply]; rfl

private theorem computable_hcomMulInput_queryCommit {γ : Type} {encIn : γ ↪ List Bool}
    {id : γ → ℕ} (hid : ComputableInPolyTime id encIn encNat) :
    ComputableInPolyTime (fun x => HComMulInput.queryCommit (id x)) encIn encHComMulInput :=
  (ComputableInPolyTime.bitsAppend (.const [true, true, false]) hid.encoding_comp).of_enc_eq
    fun x => by rw [encHComMulInput_apply]; rfl

private theorem computable_hcomMulInput_proveAnd {γ : Type} {encIn : γ ↪ List Bool}
    {a b d : γ → ℕ} (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat)
    (hd : ComputableInPolyTime d encIn encNat) :
    ComputableInPolyTime (fun x => HComMulInput.proveAnd (a x) (b x) (d x))
      encIn encHComMulInput := by
  have hpr := (ha.prod (hb.prod hd)).encoding_comp
  exact (ComputableInPolyTime.bitsAppend (.const [true, true, true, true, false])
    hpr).of_enc_eq fun x => by rw [encHComMulInput_apply]; rfl

private theorem computable_hcomMulInput_queryMul {γ : Type} {encIn : γ ↪ List Bool}
    {id : γ → ℕ} (hid : ComputableInPolyTime id encIn encNat) :
    ComputableInPolyTime (fun x => HComMulInput.queryMul (id x)) encIn encHComMulInput :=
  (ComputableInPolyTime.bitsAppend (.const [true, true, true, true, true, true, true])
    hid.encoding_comp).of_enc_eq fun x => by rw [encHComMulInput_apply]; rfl

/-- Multi-round interactive environment exercising both parties, `hComMulPartyPort`, and the routed
real-network port `hComMulOfHCom2OTRealNetPort` over `(fHCom2Word, fot Bool)` across all
corruption sets. -/
private def mulPollEnv : Environment 2 HComMulInput HComMulOutput
    HComMulOfHCom2OTRealQ HComMulOfHCom2OTRealR := fun κ z => do
  let r₁ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inl ((0 : Fin 2), .commit κ (z.headD false)))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inr (.inl ((0 : Fin 2), .commit (κ + 1) true)))
  let r₂ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inl ((1 : Fin 2), .queryCommit κ))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inl ((0 : Fin 2), .proveAnd κ (κ + 1) (κ + 2)))
  let r₃ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inl ((1 : Fin 2), .queryMul κ))
  pure (r₁.isSome || r₂.isSome || r₃.isSome || z.headD false)

private theorem isOraclePPTOn_mulPollTake_bind {α : Type} {encα : α ↪ List Bool}
    (toEnv : α → EnvParam) (htoEnv : ComputableInPolyTime toEnv encα encEnvParam)
    (ch : (WordInterface.exec hcomMulPartyPort hComMulOfHCom2OTRealNetPort).Channel)
    (q : α → List Bool) (hq : ComputableInPolyTime q encα encBits)
    {rest : α × List Bool → ProbOracleComp
      (fun _ : (WordInterface.exec hcomMulPartyPort hComMulOfHCom2OTRealNetPort).Channel ×
        List Bool => List Bool) Bool}
    (hrest : IsOraclePPTOn
      (Operation := (WordInterface.exec hcomMulPartyPort hComMulOfHCom2OTRealNetPort).Channel)
      (encProd encα encBits) encBool rest) :
    IsOraclePPTOn
      (Operation := (WordInterface.exec hcomMulPartyPort hComMulOfHCom2OTRealNetPort).Channel)
      encα encBool (fun a => List.take (toEnv a).replyBound <$> ProbOracleComp.query
        (spec := fun _ : (WordInterface.exec hcomMulPartyPort
          hComMulOfHCom2OTRealNetPort).Channel × List Bool => List Bool)
        (ch, q a) >>= fun w => rest (a, w)) := by
  have hlim₀ : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hlim : ComputableInPolyTime (fun a : α => (toEnv a).replyBound) encα encUnary := by
    fun_prop
  exact (IsOraclePPTOn.query_take ch hq hlim).bind_with hrest

private theorem mulPoll_step5_isPPT :
    let iE := WordInterface.exec hcomMulPartyPort hComMulOfHCom2OTRealNetPort
    IsOraclePPTOn (Operation := iE.Channel)
      (encProd encEnvParam (encProd encBits encBits)) encBool
      (fun p => List.take p.1.replyBound <$> ProbOracleComp.query
        (spec := fun _ : iE.Channel × List Bool => List Bool)
        (.inl (), hcomMulPartyPort.query ((1 : Fin 2), .queryMul p.1.secParam)) >>= fun w₃ =>
        pure ((hcomMulPartyPort.replyDecoder.decode p.2.1).isSome ||
          (hcomMulPartyPort.replyDecoder.decode p.2.2).isSome ||
          (hcomMulPartyPort.replyDecoder.decode w₃).isSome || p.1.aux.headD false)) := by
  have hk0 : ComputableInPolyTime (fun p : EnvParam × List Bool × List Bool => p.1.secParam)
      (encProd encEnvParam (encProd encBits encBits)) encNat := by realize_ppt
  have _ := computable_hcomMulInput_queryMul hk0
  have _ := hcomMulPartyPort.replyDecoder.computableInPolyTime
  have hf5 : ComputableInPolyTime (fun p : (EnvParam × List Bool × List Bool) × List Bool =>
      (hcomMulPartyPort.replyDecoder.decode p.1.2.1).isSome ||
        (hcomMulPartyPort.replyDecoder.decode p.1.2.2).isSome ||
        (hcomMulPartyPort.replyDecoder.decode p.2).isSome || p.1.1.aux.headD false)
      (encProd (encProd encEnvParam (encProd encBits encBits)) encBits) encBool := by
    realize_ppt
  exact isOraclePPTOn_mulPollTake_bind (fun p : EnvParam × List Bool × List Bool => p.1)
    (by realize_ppt) (.inl ())
    (fun p : EnvParam × List Bool × List Bool =>
      hcomMulPartyPort.query ((1 : Fin 2), .queryMul p.1.secParam))
    (by realize_ppt) hf5.isOraclePPTOn

private theorem mulPoll_step34_isPPT :
    let port := hComMulOfHCom2OTRealNetPort
    let iE := WordInterface.exec hcomMulPartyPort port
    IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBool
      (fun p => List.take p.1.replyBound <$> ProbOracleComp.query
        (spec := fun _ : iE.Channel × List Bool => List Bool)
        (.inl (), hcomMulPartyPort.query ((1 : Fin 2), .queryCommit p.1.secParam)) >>=
        fun w₂ => List.take p.1.replyBound <$> ProbOracleComp.query
          (spec := fun _ : iE.Channel × List Bool => List Bool)
          (.inl (), hcomMulPartyPort.query ((0 : Fin 2), .proveAnd p.1.secParam
            (p.1.secParam + 1) (p.1.secParam + 2))) >>= fun _ =>
          List.take p.1.replyBound <$> ProbOracleComp.query
            (spec := fun _ : iE.Channel × List Bool => List Bool)
            (.inl (), hcomMulPartyPort.query ((1 : Fin 2), .queryMul p.1.secParam)) >>=
            fun w₃ => pure ((hcomMulPartyPort.replyDecoder.decode p.2).isSome ||
              (hcomMulPartyPort.replyDecoder.decode w₂).isSome ||
              (hcomMulPartyPort.replyDecoder.decode w₃).isSome || p.1.aux.headD false)) := by
  have hk0 : ComputableInPolyTime (fun p : EnvParam × List Bool × List Bool => p.1.secParam)
      (encProd encEnvParam (encProd encBits encBits)) encNat := by realize_ppt
  have hk1 : ComputableInPolyTime
      (fun p : EnvParam × List Bool × List Bool => p.1.secParam + 1)
      (encProd encEnvParam (encProd encBits encBits)) encNat := by realize_ppt
  have hk2 : ComputableInPolyTime
      (fun p : EnvParam × List Bool × List Bool => p.1.secParam + 2)
      (encProd encEnvParam (encProd encBits encBits)) encNat := by realize_ppt
  have _ := computable_hcomMulInput_proveAnd hk0 hk1 hk2
  have hk0' : ComputableInPolyTime (fun p : EnvParam × List Bool => p.1.secParam)
      (encProd encEnvParam encBits) encNat := by realize_ppt
  have _ := computable_hcomMulInput_queryCommit hk0'
  have hp4 : ComputableInPolyTime (fun p : (EnvParam × List Bool × List Bool) × List Bool => p.1)
      (encProd (encProd encEnvParam (encProd encBits encBits)) encBits)
      (encProd encEnvParam (encProd encBits encBits)) := by realize_ppt
  have ht4 := isOraclePPTOn_mulPollTake_bind (fun p : EnvParam × List Bool × List Bool => p.1)
    (by realize_ppt) (.inl ())
    (fun p : EnvParam × List Bool × List Bool => hcomMulPartyPort.query
      ((0 : Fin 2), .proveAnd p.1.secParam (p.1.secParam + 1) (p.1.secParam + 2)))
    (by realize_ppt) (mulPoll_step5_isPPT.preprocess hp4)
  have hp3 : ComputableInPolyTime
      (fun p : (EnvParam × List Bool) × List Bool => (p.1.1, (p.1.2, p.2)))
      (encProd (encProd encEnvParam encBits) encBits)
      (encProd encEnvParam (encProd encBits encBits)) := by realize_ppt
  exact isOraclePPTOn_mulPollTake_bind (fun p : EnvParam × List Bool => p.1) (by realize_ppt)
    (.inl ())
    (fun p : EnvParam × List Bool =>
      hcomMulPartyPort.query ((1 : Fin 2), .queryCommit p.1.secParam))
    (by realize_ppt) (ht4.preprocess hp3)

private theorem mulPollEnv_isPPT :
    mulPollEnv.IsPPT hcomMulPartyPort hComMulOfHCom2OTRealNetPort := by
  let port := hComMulOfHCom2OTRealNetPort
  have hk0 : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encNat := by
    realize_ppt
  have hk1 : ComputableInPolyTime (fun p : EnvParam × List Bool => p.1.secParam + 1)
      (encProd encEnvParam encBits) encNat := by realize_ppt
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
      encEnvParam encBool := by realize_ppt
  have _ := computable_hcomMulInput_commit hk0 hb
  have _ := computable_hcomMulInput_commit hk1 (.const true)
  have hp2 : ComputableInPolyTime (fun p : (EnvParam × List Bool) × List Bool => p.1)
      (encProd (encProd encEnvParam encBits) encBits)
      (encProd encEnvParam encBits) := by realize_ppt
  have ht2 := isOraclePPTOn_mulPollTake_bind (fun p : EnvParam × List Bool => p.1)
    (by realize_ppt) (.inr ())
    (fun p : EnvParam × List Bool =>
      port.query (.inl ((0 : Fin 2), .commit (p.1.secParam + 1) true)))
    (by realize_ppt) (mulPoll_step34_isPPT.preprocess hp2)
  exact (isOraclePPTOn_mulPollTake_bind id (by realize_ppt) (.inl ())
    (fun e : EnvParam =>
      hcomMulPartyPort.query ((0 : Fin 2), .commit e.secParam (e.aux.headD false)))
    (by realize_ppt) ht2).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      simp only [mulPollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, WordInterface.exec,
        WordInterface.sum, WordInterface.net, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
      rfl)

private theorem mulPollEnv_cost :
    HasPolyRequestCost hcomMulPartyPort hComMulOfHCom2OTRealNetPort mulPollEnv := by
  let port := hComMulOfHCom2OTRealNetPort
  have hk0 : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
      (encProd encUnary encBits) encNat := by realize_ppt
  have hk1 : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + 1)
      (encProd encUnary encBits) encNat := by realize_ppt
  have hk2 : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + 2)
      (encProd encUnary encBits) encNat := by realize_ppt
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
      (encProd encUnary encBits) encBool := by realize_ppt
  have _ := computable_hcomMulInput_commit hk0 hb
  have _ := computable_hcomMulInput_commit hk1 (.const true)
  have _ := computable_hcomMulInput_queryCommit hk0
  have _ := computable_hcomMulInput_proveAnd hk0 hk1 hk2
  have _ := computable_hcomMulInput_queryMul hk0
  refine ⟨fun p =>
      ((hcomMulPartyPort.query ((0 : Fin 2), .commit p.1 (p.2.headD false))).length + 1) +
      (((port.query (.inl ((0 : Fin 2), .commit (p.1 + 1) true))).length + 1) +
      (((hcomMulPartyPort.query ((1 : Fin 2), .queryCommit p.1)).length + 1) +
      (((hcomMulPartyPort.query ((0 : Fin 2), .proveAnd p.1 (p.1 + 1) (p.1 + 2))).length + 1) +
      (((hcomMulPartyPort.query ((1 : Fin 2), .queryMul p.1)).length + 1) + 0)))),
    by realize_ppt, fun κ z =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ =>
              (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Stateful reply-retaining adversary that only queries one constant network endpoint `q₀` per
activation and stores the full received reply in its state: strict PPT and
`AdversaryRequestCostBounded` (not steady, since state growth tracks `p.replyBound`). -/
private abbrev replyRetainAdv {NetQ NetR CQ CR : Type}
    (net : WordPort (RoutedNetQ 2 HComMulInput NetQ) (RoutedNetR HComMulOutput NetR))
    (q₀ : RoutedNetQ 2 HComMulInput NetQ) (c₀ : CR) :
    ExecAdversary 2 HComMulInput HComMulOutput NetQ NetR CQ CR :=
  fun _ _ =>
    { State := List Bool
      init := pure []
      handle _ _ := do
        let r ← ProbOracleComp.query
          (spec := netSpec (RoutedNetQ 2 HComMulInput NetQ) (RoutedNetR HComMulOutput NetR)) q₀
        pure (c₀, net.reply r) }

private def bitsWordCodec : WordCodec (List Bool) where
  enc := encBits
  decode := id
  decode_enc _ := rfl

private theorem replyRetainAdv_isPPT {NetQ NetR CQ CR : Type}
    (net : WordPort (RoutedNetQ 2 HComMulInput NetQ) (RoutedNetR HComMulOutput NetR))
    (control : WordPort CQ CR)
    (q₀ : RoutedNetQ 2 HComMulInput NetQ) (c₀ : CR) :
    (replyRetainAdv net q₀ c₀).IsPPT net control := by
  let iNet := WordInterface.net net
  let iCtrl := WordInterface.net control
  let EArg := encHandlerCall (encPPTParam 2) (encFinite iCtrl.Channel) encBits
  have hlim : ComputableInPolyTime (fun x : PPTParam 2 × (iCtrl.Channel × List Bool) × List Bool =>
      x.1.replyBound) EArg encUnary := by
    unfold EArg encHandlerCall; fun_prop
  have hq := IsOraclePPTOn.query_take (Operation := iNet.Channel) () (.const (net.query q₀)) hlim
  have hnorm : ComputableInPolyTime (fun w => net.reply (net.replyDecoder.decode w))
      encBits encBits := by
    have _ := net.replyDecoder.computableInPolyTime
    polytime
  obtain ⟨cN, dN, hN⟩ := hnorm.polyBounded_length.exists_le
  have hc₀ : ComputableInPolyTime
      (fun _ : (PPTParam 2 × (iCtrl.Channel × List Bool) × List Bool) × List Bool =>
        control.reply c₀) (encProd EArg encBits) encBits := .const _
  have hret : ComputableInPolyTime
      (fun p : (PPTParam 2 × (iCtrl.Channel × List Bool) × List Bool) × List Bool =>
        (control.reply c₀, net.reply (net.replyDecoder.decode p.2)))
      (encProd EArg encBits) (encProd encBits encBits) :=
    hc₀.prod (hnorm.comp (ComputableInPolyTime.snd EArg encBits))
  refine ⟨{
    codec := fun _ _ => bitsWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := ((hq.bind_with
      (second := fun _ u => pure (control.reply c₀, net.reply (net.replyDecoder.decode u)))
      hret.isOraclePPTOn).congr
      fun x _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        dsimp only [wordHandle, replyRetainAdv, bitsWordCodec, WordInterface.net, iNet, iCtrl,
          StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        rfl))
    normalize := ComputableInPolyTime.snd (encPPTParam 2) encBits
    growth := fun p _ => cN * (p.replyBound + 1) ^ dN
    growth_poly := by
      have hrb : PolyBounded (fun x : PPTParam 2 × List Bool =>
          (encProd (encPPTParam 2) encBits x).length) (fun x => x.1.replyBound) :=
        PolyBounded.of_forall_le 1 1 fun x => by
          have h1 : x.1.replyBound ≤ (encPPTParam 2 x.1).length := by
            enc_len [encPPTParam_apply, encPPTParamFields]
          have h2 : (encPPTParam 2 x.1).length ≤ (encProd (encPPTParam 2) encBits x).length := by
            enc_len
          simpa only [pow_one, one_mul] using (h1.trans h2).trans (Nat.le_succ _)
      exact (PolyBounded.const cN).mul ((hrb.add (PolyBounded.const 1)).pow dN)
    preserve := fun p _ s res hx => by
      obtain ⟨rOut, hsub, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      supp_cases hsub [replyRetainAdv, WordInterface.net, StateT.run, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
        WordInterface.lowerQuery]
      refine Nat.le_trans ?_ (Nat.le_add_left _ _)
      simpa [bitsWordCodec] using (hN _).trans (Nat.mul_le_mul_left cN (Nat.pow_le_pow_left
        (Nat.add_le_add_right (List.length_take_le _ _) 1) dN)) }⟩

private theorem replyRetainAdv_cost {NetQ NetR CQ CR : Type}
    (net : WordPort (RoutedNetQ 2 HComMulInput NetQ) (RoutedNetR HComMulOutput NetR))
    (control : WordPort CQ CR)
    (q₀ : RoutedNetQ 2 HComMulInput NetQ) (c₀ : CR) :
    AdversaryRequestCostBounded net control (replyRetainAdv net q₀ c₀) :=
  ⟨fun _ _ => (net.query q₀).length + 1, PolyBounded.const _, fun _ _ _ =>
    OracleComp.IsCostBounded.mono
      ((OracleComp.IsCostBounded.query (cost := (WordInterface.net net).requestCost)
        (Sum.inr q₀)).bind fun _ => OracleComp.IsCostBounded.pure _ 0)
      (by simp [WordInterface.net])⟩

/-- Positive non-vacuity check across all four static corruption sets `C : Finset (Fin 2)` with the
growing sampler `1 ^ κ`: all nine public declarations, `fun κ => 2 ^ κ` and super-exponential
`fun κ => 2 ^ 2 ^ κ` cap-theorem specializations, and non-steady `replyRetainAdv`. -/
private example (C : Finset (Fin 2)) :
    let cap : ℕ → ℕ := fun κ => κ + 2
    let D := dummyAdversary 2 HComMulOfHCom2OTRealQ HComMulOfHCom2OTRealR
    let S := hComMulWordSimOfHCom2OT cap
    let port := hComMulOfHCom2OTRealNetPort
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    let A_ns := replyRetainAdv port (.inl ((0 : Fin 2), .queryCommit 0)) (.inl none)
    let S_ns := replyRetainAdv hcomMulIdealNetPort (.inl ((0 : Fin 2), .queryCommit 0)) (.inl none)
    (hComMulOfHCom2OTExecCutSource port).Eligible port D ∧
    (hComMulOfHCom2OTExecCutSource port).Tests hcomMulPartyPort port D C mulPollEnv ∧
    (hComMulExecCutTarget cap port).Tests hcomMulPartyPort port S C mulPollEnv ∧
    (hComMulExecCutTarget cap port).Tests hcomMulPartyPort port (compSim S D) C mulPollEnv ∧
    Computational.ExecCap hcomMulPartyPort hcomMulBackPort port
      (fHComMulWord fun κ => 2 ^ 2 ^ κ).toProtocol S_ns C mulPollEnv ∧
    Computational.ExecCap hcomMulPartyPort hComMulOfHCom2OTCompNetPort port
      (hComMulWordProtocolOfHCom2OT fun κ => 2 ^ 2 ^ κ) A_ns C mulPollEnv ∧
    IsPPT encBool (fun κ z => exec (fHComMulWord cap).toProtocol S C mulPollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (fHComMulWord cap).toProtocol (compSim S D) C mulPollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (hComMulWordProtocolOfHCom2OT cap) D C mulPollEnv κ z) ∧
    IsPPT encBool (fun κ z =>
      exec (fHComMulWord fun κ => 2 ^ κ).toProtocol
        (compSim (hComMulWordSimOfHCom2OT fun κ => 2 ^ κ) D) C mulPollEnv κ z) ∧
    IsPPT encBool (fun κ z =>
      exec (hComMulWordProtocolOfHCom2OT fun κ => 2 ^ κ) D C mulPollEnv κ z) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (hComMulWordProtocolOfHCom2OT cap) D C mulPollEnv) draw κ)
      (Computational.sampled (exec (fHComMulWord cap).toProtocol S C mulPollEnv) draw κ)) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (hComMulWordProtocolOfHCom2OT cap) D C mulPollEnv) draw κ)
      (Computational.sampled
        (exec (fHComMulWord cap).toProtocol (compSim S D) C mulPollEnv) draw κ)) := by
  intro cap D S port draw A_ns S_ns
  have hcap : ComputableInPolyTime cap encUnary encNat := by realize_ppt
  have hcapPoly : PolynomiallyBounded cap := by fun_prop
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  have hD : (hComMulOfHCom2OTExecCutSource port).Eligible port D :=
    hComMulOfHCom2OTSource_eligible_dummy
  have hZ : (hComMulOfHCom2OTExecCutSource port).Tests hcomMulPartyPort port D C mulPollEnv :=
    ⟨mulPollEnv_isPPT, mulPollEnv_cost⟩
  have hdummy := hComMulWordOfHCom2OT_execCut_dummy_witness hcap hcapPoly
  have hadm := hComMulWordOfHCom2OT_execCut_admissible_witness hcap hcapPoly port hD
  refine ⟨hD, hZ, hdummy.carry C mulPollEnv hZ, hadm.carry C mulPollEnv hZ,
    execCap_fHComMulWord_of_cost (fun κ => 2 ^ 2 ^ κ)
      (replyRetainAdv_isPPT
        hcomMulIdealNetPort port (.inl ((0 : Fin 2), .queryCommit 0)) (.inl none))
      (replyRetainAdv_cost
        hcomMulIdealNetPort port (.inl ((0 : Fin 2), .queryCommit 0)) (.inl none))
      C mulPollEnv mulPollEnv_cost,
    execCap_hComMulWordProtocolOfHCom2OT_of_cost (fun κ => 2 ^ 2 ^ κ)
      (replyRetainAdv_isPPT port port (.inl ((0 : Fin 2), .queryCommit 0)) (.inl none))
      (replyRetainAdv_cost port port (.inl ((0 : Fin 2), .queryCommit 0)) (.inl none))
      C mulPollEnv mulPollEnv_cost,
    hdummy.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex hcomMulIn)
      (fHComMulWord_isPPT hcap).toProtocol hZ,
    isPPT_ideal_exec_hComMulWordOfHCom2OT_execCut hcap port hD C mulPollEnv hZ,
    isPPT_real_exec_hComMulWordOfHCom2OT_execCut hcap port hD C mulPollEnv hZ,
    isPPT_ideal_exec_hComMulWordOfHCom2OT_execCut computable_two_pow port hD C mulPollEnv hZ,
    isPPT_real_exec_hComMulWordOfHCom2OT_execCut computable_two_pow port hD C mulPollEnv hZ,
    hdummy.close C mulPollEnv hZ draw hdraw,
    hadm.close C mulPollEnv hZ draw hdraw⟩

/-- Emulation over an arbitrary `control` port. -/
private example {Q R : Type} (control : WordPort Q R) :
    let cap : ℕ → ℕ := fun κ => κ + 2
    Computational.EmulatesOn hcomMulPartyPort control
      (hComMulOfHCom2OTExecCutSource control) (hComMulExecCutTarget cap control)
      (hComMulWordProtocolOfHCom2OT cap) (fHComMulWord cap).toProtocol :=
  hComMulWordOfHCom2OT_emulatesOn_execCut_admissible (by realize_ppt) (by fun_prop) control

/-! #### Separation from uncapped `hComMulTarget` (#10521) -/

private def doublingAdv : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2OTCompNetQ
    HComMulOfHCom2OTCompNetR (List Bool) (List Bool) :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle w _ := pure (w ++ w, PUnit.unit) }

private theorem doublingAdv_isPPT :
    doublingAdv.IsPPT hComMulOfHCom2OTRealNetPort bitsPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2) EArg encBits := by
    unfold EArg encHandlerCall; fun_prop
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
    SteadyAdversaryAdmissible hComMulOfHCom2OTRealNetPort bitsPort doublingAdv where
  steady := by
    obtain ⟨a⟩ := doublingAdv_isPPT
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

private def feedbackEnv : Environment 2 HComMulInput HComMulOutput (List Bool) (List Bool) :=
  fun κ _ => do
    let _ ← OracleComp.iterate (κ + 1)
      (fun w => ProbOracleComp.query (spec := execSpec 2 _ _ (List Bool) (List Bool)) (.inr w))
      [true]
    pure true

private theorem feedbackEnv_isPPT : feedbackEnv.IsPPT hcomMulPartyPort bitsPort := by
  let iE := WordInterface.exec hcomMulPartyPort bitsPort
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

private theorem absorbAdversary_doublingAdv_iterate (C : Finset (Fin 2)) (κ k : ℕ)
    (w : List Bool) (s : (liftAdversary (doublingAdv κ C)).State) :
    (liftAdversary (doublingAdv κ C)).runFrom
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec 2 HComMulInput HComMulOutput (List Bool) (List Bool)) (.inr u)) w) s =
      pure (Nat.iterate (fun u => u ++ u) k w, s) := by
  induction k generalizing w s with
  | zero => simp [OracleComp.iterate_zero, Machine.runFrom_pure]
  | succ k ih =>
    have hstep : ((liftAdversary (doublingAdv κ C)).handle (Sum.inr w)).run s =
        pure (w ++ w, s) := by
      rcases s with ⟨⟩
      simp [doublingAdv, liftAdversary, Machine.liftRight, StateT.run,
        Machine.liftRightProgram_pure]
    rw [OracleComp.iterate_succ_bind, Machine.runFrom_bind, Machine.runFrom_query, hstep,
      pure_bind, ih, Function.iterate_succ_apply]

private theorem two_pow_mul_le_of_repliesFitOn {ιI : Type} {I : ιI → Type} {iI : WordInterface I}
    {M : Machine I (execSpec 2 HComMulInput HComMulOutput (List Bool) (List Bool))}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool → ProbOracleComp (execSpec 2 HComMulInput HComMulOutput
      (List Bool) (List Bool)) Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec hcomMulPartyPort bitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec 2 HComMulInput HComMulOutput (List Bool) (List Bool)) (.inr u)) w >>=
        cont)
      s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := execSpec 2 HComMulInput HComMulOutput
      (List Bool) (List Bool)) (.inr w) >>= _) = prog at hfit
    cases hfit with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      obtain ⟨s', hs'⟩ := hM w s
      have hmem : ((w ++ w, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hs']; exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hlen : (w ++ w).length ≤ L := fits _ hmem
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa [two_mul] using hlen
      · have h := ih hk (w ++ w) s' (next _ hmem)
        rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
        exact h

private theorem not_adversaryCap_feedbackEnv {NQ NR : Type} {net : WordPort NQ NR}
    {S : Adversary 2 (List Bool) (List Bool) NQ NR} (C : Finset (Fin 2))
    (hS : ∀ κ w s, ∃ s', ((S κ C).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap hcomMulPartyPort net bitsPort S C feedbackEnv := by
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

/-- Separation across all `C : Finset (Fin 2)`: uncapped `hComMulOfHCom2OTSource` and
`hComMulTarget` admit `(doublingAdv, S, feedbackEnv)`, whereas `hComMulExecCutTarget` rejects
`(S, feedbackEnv)` via `2 ^ (κ + 1)` reply growth and hence `hComMulOfHCom2OTExecCutSource` rejects
`(doublingAdv, feedbackEnv)`. -/
private example (C : Finset (Fin 2)) :
    let cap : ℕ → ℕ := fun κ => κ + 2
    let S := compSim (hComMulWordSimOfHCom2OT cap) doublingAdv
    (hComMulOfHCom2OTExecCutSource bitsPort).Eligible bitsPort doublingAdv ∧
    (hComMulOfHCom2OTSource bitsPort).Tests hcomMulPartyPort bitsPort doublingAdv C feedbackEnv ∧
    Computational.Witness hcomMulPartyPort bitsPort (hComMulOfHCom2OTSource bitsPort)
      (hComMulTarget (List Bool) (List Bool)) (hComMulWordProtocolOfHCom2OT cap)
      (fHComMulWord cap).toProtocol doublingAdv S ∧
    (hComMulTarget (List Bool) (List Bool)).Tests hcomMulPartyPort bitsPort S C feedbackEnv ∧
    ¬ (hComMulExecCutTarget cap bitsPort).Tests hcomMulPartyPort bitsPort S C feedbackEnv ∧
    ¬ (hComMulOfHCom2OTExecCutSource bitsPort).Tests hcomMulPartyPort bitsPort doublingAdv C
      feedbackEnv := by
  intro cap S
  have hcap : ComputableInPolyTime cap encUnary encNat := by realize_ppt
  have hcapPoly : PolynomiallyBounded cap := by fun_prop
  have hA : (hComMulOfHCom2OTExecCutSource bitsPort).Eligible bitsPort doublingAdv :=
    ⟨doublingAdv_isPPT, doublingAdv_steady⟩
  have hSrc : (hComMulOfHCom2OTSource bitsPort).Tests hcomMulPartyPort bitsPort doublingAdv C
      feedbackEnv := ⟨feedbackEnv_isPPT, .inr ⟨0, fun κ z => by
    have hRF (s : (liftAdversary (doublingAdv κ C)).State) :
        Prod.fst <$> (liftAdversary (doublingAdv κ C)).runFrom (feedbackEnv κ z) s =
          pure true := by
      rw [feedbackEnv, map_eq_bind_pure_comp, Machine.runFrom_bind,
        absorbAdversary_doublingAdv_iterate, pure_bind, Machine.runFrom_pure, pure_bind]
      rfl
    have hAbs : absorbAdversary C doublingAdv feedbackEnv κ z = pure true := by
      rw [absorbAdversary, Machine.link]
      simp only [hRF]
      simp only [doublingAdv, liftAdversary, Machine.liftRight, ProbOracleComp.sample_pure,
        pure_bind]
    rw [hAbs]
    simpa only [Polynomial.eval_zero] using OracleComp.IsCostBounded.pure _ 0⟩⟩
  have hUncappedW : Computational.Witness hcomMulPartyPort bitsPort
      (hComMulOfHCom2OTSource bitsPort) (hComMulTarget (List Bool) (List Bool))
      (hComMulWordProtocolOfHCom2OT cap) (fHComMulWord cap).toProtocol doublingAdv S := by
    have w := hComMulWordOfHCom2OT_concreteWitness hcap bitsPort hA
    refine ⟨w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun C' Z hZ draw _ => ?_⟩
    obtain hC | ⟨pZ, hpZ⟩ := hZ.2
    · exact negligible_of_le (negligible_hComMulOfHCom2OTErr hcapPoly (.const 0)) fun κ =>
        w.bound κ 0 C' Z draw (.inl hC)
    · exact negligible_of_le (negligible_hComMulOfHCom2OTErr hcapPoly (by fun_prop)) fun κ =>
        w.bound κ (pZ.eval κ) C' Z draw (.inr fun z _ => hpZ κ z)
  have hrej : ¬ (hComMulExecCutTarget cap bitsPort).Tests hcomMulPartyPort bitsPort S C
      feedbackEnv := fun h =>
    not_adversaryCap_feedbackEnv C (fun κ w s => ⟨s, by
      simp only [S, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
      rfl⟩) h.2.1
  exact ⟨hA, hSrc, hUncappedW, ⟨feedbackEnv_isPPT, trivial⟩, hrej,
    fun h => hrej ((hComMulWordOfHCom2OT_execCut_admissible_witness hcap hcapPoly bitsPort
      hA).carry C feedbackEnv h)⟩

end CslibFrontierTests.Crypto.UCDummyAdversary.HComMulOfHCom2OTExecCutTests
