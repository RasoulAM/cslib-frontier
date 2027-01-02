/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordOfBitOTExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.ProtocolWord.PPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.PPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom2.BitOTExecCut
import CslibFrontier.Crypto.Protocols.UC.DummyAdversaryConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.Set.Finite.List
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

set_option linter.privateModule false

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

/-- Multi-round interactive environment exercising both parties, `hcomMulPartyPort`, and the routed
party branch of any `hcomMulPartyPort.sum compPort` real-network port across all corruption
sets. -/
private def mulPollEnv {NetQ NetR : Type} : Environment 2 HComMulInput HComMulOutput
    (RoutedNetQ 2 HComMulInput NetQ) (RoutedNetR HComMulOutput NetR) := fun κ z => do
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

private theorem isOraclePPTOn_mulPollTake_bind {Q R α : Type} (port : WordPort Q R)
    {encα : α ↪ List Bool}
    (toEnv : α → EnvParam) (htoEnv : ComputableInPolyTime toEnv encα encEnvParam)
    (ch : (WordInterface.exec hcomMulPartyPort port).Channel)
    (q : α → List Bool) (hq : ComputableInPolyTime q encα encBits)
    {rest : α × List Bool → ProbOracleComp
      (fun _ : (WordInterface.exec hcomMulPartyPort port).Channel ×
        List Bool => List Bool) Bool}
    (hrest : IsOraclePPTOn
      (Operation := (WordInterface.exec hcomMulPartyPort port).Channel)
      (encProd encα encBits) encBool rest) :
    IsOraclePPTOn
      (Operation := (WordInterface.exec hcomMulPartyPort port).Channel)
      encα encBool (fun a => List.take (toEnv a).replyBound <$> ProbOracleComp.query
        (spec := fun _ : (WordInterface.exec hcomMulPartyPort port).Channel × List Bool =>
          List Bool)
        (ch, q a) >>= fun w => rest (a, w)) := by
  have hlim₀ : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hlim : ComputableInPolyTime (fun a : α => (toEnv a).replyBound) encα encUnary := by
    fun_prop
  exact (IsOraclePPTOn.query_take ch hq hlim).bind_with hrest

private theorem mulPoll_step5_isPPT {Q R : Type} (port : WordPort Q R) :
    let iE := WordInterface.exec hcomMulPartyPort port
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
  exact isOraclePPTOn_mulPollTake_bind port (fun p : EnvParam × List Bool × List Bool => p.1)
    (by realize_ppt) (.inl ())
    (fun p : EnvParam × List Bool × List Bool =>
      hcomMulPartyPort.query ((1 : Fin 2), .queryMul p.1.secParam))
    (by realize_ppt) hf5.isOraclePPTOn

private theorem mulPoll_step34_isPPT {Q R : Type} (port : WordPort Q R) :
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
  have ht4 := isOraclePPTOn_mulPollTake_bind port (fun p : EnvParam × List Bool × List Bool => p.1)
    (by realize_ppt) (.inl ())
    (fun p : EnvParam × List Bool × List Bool => hcomMulPartyPort.query
      ((0 : Fin 2), .proveAnd p.1.secParam (p.1.secParam + 1) (p.1.secParam + 2)))
    (by realize_ppt) ((mulPoll_step5_isPPT port).preprocess hp4)
  have hp3 : ComputableInPolyTime
      (fun p : (EnvParam × List Bool) × List Bool => (p.1.1, (p.1.2, p.2)))
      (encProd (encProd encEnvParam encBits) encBits)
      (encProd encEnvParam (encProd encBits encBits)) := by realize_ppt
  exact isOraclePPTOn_mulPollTake_bind port (fun p : EnvParam × List Bool => p.1) (by realize_ppt)
    (.inl ())
    (fun p : EnvParam × List Bool =>
      hcomMulPartyPort.query ((1 : Fin 2), .queryCommit p.1.secParam))
    (by realize_ppt) (ht4.preprocess hp3)

private theorem mulPollEnv_isPPT {NetQ NetR : Type} (compPort : WordPort NetQ NetR) :
    (mulPollEnv (NetQ := NetQ) (NetR := NetR)).IsPPT
      hcomMulPartyPort (hcomMulPartyPort.sum compPort) := by
  let port := hcomMulPartyPort.sum compPort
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
  have ht2 := isOraclePPTOn_mulPollTake_bind port (fun p : EnvParam × List Bool => p.1)
    (by realize_ppt) (.inr ())
    (fun p : EnvParam × List Bool =>
      port.query (.inl ((0 : Fin 2), .commit (p.1.secParam + 1) true)))
    (by realize_ppt) ((mulPoll_step34_isPPT port).preprocess hp2)
  exact (isOraclePPTOn_mulPollTake_bind port id (by realize_ppt) (.inl ())
    (fun e : EnvParam =>
      hcomMulPartyPort.query ((0 : Fin 2), .commit e.secParam (e.aux.headD false)))
    (by realize_ppt) ht2).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      simp only [mulPollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, WordInterface.exec,
        WordInterface.sum, WordInterface.net, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
      rfl)

private theorem mulPollEnv_cost {NetQ NetR : Type} (compPort : WordPort NetQ NetR) :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomMulPartyPort (hcomMulPartyPort.sum compPort)).requestCost
        (mulPollEnv (NetQ := NetQ) (NetR := NetR) κ z) (B (κ, z)) := by
  let port := hcomMulPartyPort.sum compPort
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
    ⟨mulPollEnv_isPPT hComMulOfHCom2OTCompNetPort, mulPollEnv_cost hComMulOfHCom2OTCompNetPort⟩
  have hdummy := hComMulWordOfHCom2OT_execCut_dummy_witness hcap hcapPoly
  have hadm := hComMulWordOfHCom2OT_execCut_admissible_witness hcap hcapPoly port hD
  refine ⟨hD, hZ, hdummy.carry C mulPollEnv hZ, hadm.carry C mulPollEnv hZ,
    execCap_fHComMulWord_of_cost (fun κ => 2 ^ 2 ^ κ)
      (replyRetainAdv_isPPT
        hcomMulIdealNetPort port (.inl ((0 : Fin 2), .queryCommit 0)) (.inl none))
      (replyRetainAdv_cost
        hcomMulIdealNetPort port (.inl ((0 : Fin 2), .queryCommit 0)) (.inl none))
      C mulPollEnv hZ.2,
    execCap_hComMulWordProtocolOfHCom2OT_of_cost (fun κ => 2 ^ 2 ^ κ)
      (replyRetainAdv_isPPT port port (.inl ((0 : Fin 2), .queryCommit 0)) (.inl none))
      (replyRetainAdv_cost port port (.inl ((0 : Fin 2), .queryCommit 0)) (.inl none))
      C mulPollEnv hZ.2,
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

private def doublingAdv {NetQ NetR : Type} :
    ExecAdversary 2 HComMulInput HComMulOutput NetQ NetR (List Bool) (List Bool) :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle w _ := pure (w ++ w, PUnit.unit) }

private theorem doublingAdv_isPPT {NetQ NetR : Type}
    (net : WordPort (RoutedNetQ 2 HComMulInput NetQ) (RoutedNetR HComMulOutput NetR)) :
    (doublingAdv (NetQ := NetQ) (NetR := NetR)).IsPPT net bitsPort := by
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

private theorem doublingAdv_steady {NetQ NetR : Type}
    (net : WordPort (RoutedNetQ 2 HComMulInput NetQ) (RoutedNetR HComMulOutput NetR)) :
    SteadyAdversaryAdmissible net bitsPort (doublingAdv (NetQ := NetQ) (NetR := NetR)) where
  steady := by
    obtain ⟨a⟩ := doublingAdv_isPPT net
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

private theorem absorbAdversary_doublingAdv_iterate {NetQ NetR : Type} (C : Finset (Fin 2))
    (κ k : ℕ) (w : List Bool)
    (s : (liftAdversary (doublingAdv (NetQ := NetQ) (NetR := NetR) κ C)).State) :
    (liftAdversary (doublingAdv (NetQ := NetQ) (NetR := NetR) κ C)).runFrom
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

private theorem absorbAdversary_doublingAdv_feedbackEnv_polyBounded {NetQ NetR : Type}
    (C : Finset (Fin 2)) :
    (absorbAdversary C (doublingAdv (NetQ := NetQ) (NetR := NetR)) feedbackEnv).PolyBounded 0 :=
  fun κ z => by
    have hRF (s : (liftAdversary (doublingAdv (NetQ := NetQ) (NetR := NetR) κ C)).State) :
        Prod.fst <$> (liftAdversary (doublingAdv (NetQ := NetQ) (NetR := NetR) κ C)).runFrom
          (feedbackEnv κ z) s = pure true := by
      rw [feedbackEnv, map_eq_bind_pure_comp, Machine.runFrom_bind,
        absorbAdversary_doublingAdv_iterate, pure_bind, Machine.runFrom_pure, pure_bind]
      rfl
    have hAbs : absorbAdversary C (doublingAdv (NetQ := NetQ) (NetR := NetR)) feedbackEnv κ z =
        pure true := by
      rw [absorbAdversary, Machine.link]
      simp only [hRF]
      simp only [doublingAdv, liftAdversary, Machine.liftRight, ProbOracleComp.sample_pure,
        pure_bind]
    rw [hAbs]
    simpa only [Polynomial.eval_zero] using OracleComp.IsCostBounded.pure _ 0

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
    ⟨doublingAdv_isPPT hComMulOfHCom2OTRealNetPort,
      doublingAdv_steady hComMulOfHCom2OTRealNetPort⟩
  have hSrc : (hComMulOfHCom2OTSource bitsPort).Tests hcomMulPartyPort bitsPort doublingAdv C
      feedbackEnv :=
    ⟨feedbackEnv_isPPT, .inr ⟨0, absorbAdversary_doublingAdv_feedbackEnv_polyBounded C⟩⟩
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

/-! ### External tests for `HComMulWordOfBitOTExecCut` (#1212, #10521) -/

/-- `replyRetainAdv` is genuinely not `SteadyAdversaryAdmissible`: distinct
`.inl (some (.committed k))` replies yield arbitrarily many reachable states as `replyBound` grows,
contradicting any `replyBound`-independent additive state-growth bound by pigeonhole. -/
private theorem not_steady_replyRetainAdv {NetQ NetR CQ CR : Type}
    (net : WordPort (RoutedNetQ 2 HComMulInput NetQ) (RoutedNetR HComMulOutput NetR))
    (control : WordPort CQ CR) (q₀ : RoutedNetQ 2 HComMulInput NetQ) (c₀ : CR) :
    ¬ SteadyAdversaryAdmissible net control (replyRetainAdv net q₀ c₀) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let s0 : (replyRetainAdv (CQ := CQ) net q₀ c₀ 0 ∅).State := ([] : List Bool)
  let L := ((cert.codec 0 ∅).enc s0).length + cert.growth ⟨0, 0, ∅⟩ []
  let N := (L + 1) * 2 ^ L + 1
  let rawOf (k : Fin N) : RoutedNetR HComMulOutput NetR := .inl (some (.committed k.val))
  let replyOf (k : Fin N) : List Bool := net.reply (rawOf k)
  let rcap := (Finset.univ : Finset (Fin N)).sup fun k => (replyOf k).length
  let req0 : (WordInterface.net control).Channel × List Bool := ((), [])
  have hlen : ∀ k : Fin N, ((cert.codec 0 ∅).enc (replyOf k)).length ≤ L := fun k => by
    have hmem : (control.reply c₀, (cert.codec 0 ∅).enc (replyOf k)) ∈ OracleComp.support
        (wordHandle (replyRetainAdv net q₀ c₀) (WordInterface.net net) (WordInterface.net control)
          cert.codec ⟨0, rcap, ∅⟩ req0 ((cert.codec 0 ∅).enc s0)) := by
      rw [wordHandle, WordCodec.decode_enc]
      dsimp only [replyRetainAdv, StateT.run, s0]
      rw [ProbOracleComp.lowerWith_bind]
      refine OracleComp.mem_supportWith_map_iff.mpr ⟨(c₀, replyOf k), ?_, rfl⟩
      refine OracleComp.mem_supportWith_bind_iff.mpr ⟨rawOf k, ?_, ?_⟩
      · exact (WordInterface.net net).mem_support_lowerWith_query q₀ (rawOf k) rcap
          (Finset.le_sup (f := fun j => (replyOf j).length) (Finset.mem_univ k))
      · rw [ProbOracleComp.lowerWith_pure]
        exact Set.mem_singleton_self _
    exact (cert.preserve ⟨0, rcap, ∅⟩ req0 s0 _ hmem).trans
      (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ rcap []) _)
  let φ : Fin N → Fin (L + 1) × (Fin L → Bool) := fun k =>
    let w := (cert.codec 0 ∅).enc (replyOf k)
    (⟨w.length, Nat.lt_succ_of_le (hlen k)⟩, fun i => w.getD i false)
  have hφ : Function.Injective φ := fun k₁ k₂ h => by
    have hlenEq : ((cert.codec 0 ∅).enc (replyOf k₁)).length =
        ((cert.codec 0 ∅).enc (replyOf k₂)).length := congrArg (Fin.val ∘ Prod.fst) h
    have hw : (cert.codec 0 ∅).enc (replyOf k₁) = (cert.codec 0 ∅).enc (replyOf k₂) :=
      List.ext_getElem hlenEq fun i hi _ => by
        have hbit := congrFun (congrArg Prod.snd h) ⟨i, hi.trans_le (hlen k₁)⟩
        dsimp only [φ] at hbit
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlenEq ▸ hi)] at hbit
        simpa only [Option.getD_some] using hbit
    have hdec := congrArg net.replyDecoder.decode ((cert.codec 0 ∅).enc.injective hw)
    simp only [replyOf, net.replyDecoder.decode_enc, rawOf] at hdec
    exact Fin.ext (HComMulOutput.committed.inj (Option.some.inj (Sum.inl.inj hdec)))
  have hcard := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, N] at hcard
  omega

private def scalePollStep {Q R : Type} (_ : Unit) :
    ProbOracleComp (execSpec 2 HComMulInput HComMulOutput Q R) Unit :=
  (fun _ => ()) <$> ProbOracleComp.query
    (spec := execSpec 2 HComMulInput HComMulOutput Q R) (.inl ((1 : Fin 2), .queryMul 0))

/-- Environment polling party `1` exactly `κ + z.length` times and then sampling one private fair
bit: its request cost grows without constant bound in both `κ` and `z.length`, and its private coin
separates `ProbOracleComp.IsQueryBounded` from `OracleComp.IsQueryBounded`. -/
private noncomputable def scalePollEnv {Q R : Type} :
    Environment 2 HComMulInput HComMulOutput Q R := fun κ z => do
  let _ ← OracleComp.iterate (κ + z.length) (scalePollStep (Q := Q) (R := R)) ()
  ProbOracleComp.sample (ProbComp.uniform Bool)

private theorem scalePollEnv_isPPT {Q R : Type} (control : WordPort Q R) :
    (scalePollEnv (Q := Q) (R := R)).IsPPT hcomMulPartyPort control := by
  let iE := WordInterface.exec hcomMulPartyPort control
  have hcnt : ComputableInPolyTime (fun e : EnvParam => e.secParam + e.aux.length)
      encEnvParam encUnary := by realize_ppt
  have hq : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encUnit) encBits
      (fun p => List.take p.1.replyBound <$> ProbOracleComp.query
        (spec := fun _ : iE.Channel × List Bool => List Bool)
        (.inl (), hcomMulPartyPort.query ((1 : Fin 2), .queryMul 0))) :=
    IsOraclePPTOn.query_take (Sum.inl () : iE.Channel) (.const _) (by fun_prop)
  let step (e : EnvParam) (_ : Unit) : FunctionOracleComp iE.Channel Unit :=
    (fun _ => ()) <$> (List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : iE.Channel × List Bool => List Bool)
      (.inl (), hcomMulPartyPort.query ((1 : Fin 2), .queryMul 0)))
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + e.aux.length) (step := step)
    hcnt (ComputableInPolyTime.const (encOut := encUnit) ())
    (hq.map (ComputableInPolyTime.const (encOut := encUnit) ())) (PolyBounded.const 0)
    fun _ _ _ _ => Nat.le_add_right _ _
  have hcoin := (isPPTOn_uniform_bool encUnit).isOraclePPTOn (Operation := iE.Channel)
  refine (hloop.bind hcoin).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [scalePollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_sample, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => ProbOracleComp.sample (ProbComp.uniform Bool))
    (congrArg (fun f => OracleComp.iterate (e.secParam + e.aux.length) f ()) (funext fun _ => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate, scalePollStep,
    ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
    Functor.map_map]
  rfl

private theorem scalePollEnv_isCostBounded {Q R : Type}
    (extCost : (Fin 2 × HComMulInput) ⊕ Q → ℕ) (κ : ℕ) (z : List Bool) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) extCost)
      (scalePollEnv (Q := Q) (R := R) κ z)
      ((κ + z.length) * extCost (.inl ((1 : Fin 2), .queryMul 0))) := by
  let cost : ℕ ⊕ ((Fin 2 × HComMulInput) ⊕ Q) → ℕ := Sum.elim (fun _ => 0) extCost
  let c := extCost (.inl ((1 : Fin 2), .queryMul 0))
  have hiter : ∀ k : ℕ, OracleComp.IsCostBounded cost
      (OracleComp.iterate k (scalePollStep (Q := Q) (R := R)) () >>=
        fun _ => ProbOracleComp.sample (ProbComp.uniform Bool)) (k * c) := by
    intro k
    induction k with
    | zero =>
      rw [OracleComp.iterate_zero, pure_bind, Nat.zero_mul]
      exact ProbOracleComp.isCostBounded_sample extCost (ProbComp.uniform Bool)
    | succ k ih =>
      rw [OracleComp.iterate_succ_bind, bind_assoc]
      exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (cost := cost)
          (Sum.inr (Sum.inl ((1 : Fin 2), .queryMul 0))))).bind fun _ => ih).mono (by
            change c + k * c ≤ (k + 1) * c
            rw [Nat.succ_mul, Nat.add_comm])
  exact hiter (κ + z.length)

private theorem scalePollEnv_cost {Q R : Type} (control : WordPort Q R) :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomMulPartyPort control).requestCost
        (scalePollEnv (Q := Q) (R := R) κ z) (B (κ, z)) :=
  let c := (hcomMulPartyPort.query ((1 : Fin 2), .queryMul 0)).length + 1
  ⟨fun p => (p.1 + p.2.length) * c, by realize_ppt, fun κ z =>
    scalePollEnv_isCostBounded
      (fun q => ((WordInterface.exec hcomMulPartyPort control).request q).length + 1) κ z⟩

private theorem le_of_scalePollEnv_isCostBounded {Q R : Type}
    {cost : ℕ ⊕ ((Fin 2 × HComMulInput) ⊕ Q) → ℕ}
    (hq : 1 ≤ cost (.inr (.inl ((1 : Fin 2), .queryMul 0)))) {κ K : ℕ} {z : List Bool}
    (h : OracleComp.IsCostBounded cost (scalePollEnv (Q := Q) (R := R) κ z) K) :
    κ + z.length + cost (.inl (Fintype.card Bool - 1)) ≤ K := by
  have hiter : ∀ k m : ℕ, OracleComp.IsCostBounded cost
      (OracleComp.iterate k (scalePollStep (Q := Q) (R := R)) () >>=
        fun _ => ProbOracleComp.sample (ProbComp.uniform Bool)) m →
      k + cost (.inl (Fintype.card Bool - 1)) ≤ m := by
    intro k
    induction k with
    | zero =>
      intro m hm
      rw [OracleComp.iterate_zero, pure_bind] at hm
      have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp hm).1
      omega
    | succ k ih =>
      intro m hm
      rw [OracleComp.iterate_succ_bind, bind_assoc, scalePollStep, bind_map_left] at hm
      obtain ⟨h1, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hm
      have hrec := ih _ (hcont none)
      omega
  exact hiter (κ + z.length) K h

/-- Positive non-vacuity check across all four static corruption sets `C : Finset (Fin 2)` with the
growing sampler `1 ^ κ`, exercising `hComMulWordOfBitOTExecCutSource`,
`hComMulWordOfBitOT_execCut_dummy_witness`, `hComMulWordOfBitOT_execCut_admissible_witness`,
`execCap_hComMulWordProtocolOfBitOT_of_cost`, `isPPT_ideal_exec_hComMulWordOfBitOT_execCut`, and
`isPPT_real_exec_hComMulWordOfBitOT_execCut` on both `dummyAdversary` and the provably non-steady
`replyRetainAdv`. -/
private example (C : Finset (Fin 2)) :
    let cap : ℕ → ℕ := fun κ => κ + 2
    let port := hComMulOfBitOTRealNetPort
    let D := dummyAdversary 2 HComMulOfBitOTRealQ HComMulOfBitOTRealR
    let S := hComMulWordSimOfBitOT cap
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    let A_ns := replyRetainAdv port (.inl ((0 : Fin 2), .queryCommit 0)) (.inl none)
    (hComMulWordOfBitOTExecCutSource port).Eligible port D ∧
    ¬ SteadyAdversaryAdmissible port port A_ns ∧
    ¬ (hComMulWordOfBitOTExecCutSource port).Eligible port A_ns ∧
    (hComMulExecCutTarget cap port).Tests hcomMulPartyPort port S C mulPollEnv ∧
    (hComMulExecCutTarget cap port).Tests hcomMulPartyPort port (compSim S D) C mulPollEnv ∧
    Computational.ExecCap hcomMulPartyPort hComMulOfBitOTCompNetPort port
      (hComMulWordProtocolOfBitOT cap) A_ns C mulPollEnv ∧
    IsPPT encBool (fun κ z => exec (fHComMulWord cap).toProtocol S C mulPollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (fHComMulWord cap).toProtocol (compSim S D) C mulPollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (hComMulWordProtocolOfBitOT cap) D C mulPollEnv κ z) ∧
    IsPPT encBool (fun κ z =>
      exec (fHComMulWord cap).toProtocol (compSim S A_ns) C mulPollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (hComMulWordProtocolOfBitOT cap) A_ns C mulPollEnv κ z) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (hComMulWordProtocolOfBitOT cap) D C mulPollEnv) draw κ)
      (Computational.sampled (exec (fHComMulWord cap).toProtocol S C mulPollEnv) draw κ)) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (hComMulWordProtocolOfBitOT cap) D C mulPollEnv) draw κ)
      (Computational.sampled
        (exec (fHComMulWord cap).toProtocol (compSim S D) C mulPollEnv) draw κ)) := by
  intro cap port D S draw A_ns
  have hcap : ComputableInPolyTime cap encUnary encUnary := by realize_ppt
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  have hD : (hComMulWordOfBitOTExecCutSource port).Eligible port D :=
    hComMulOfBitOTSource_eligible_dummy
  have hZppt := mulPollEnv_isPPT hComMulOfBitOTCompNetPort
  have hZcost := mulPollEnv_cost hComMulOfBitOTCompNetPort
  have hZD : (hComMulWordOfBitOTExecCutSource port).Tests hcomMulPartyPort port D C mulPollEnv :=
    ⟨hZppt, hZcost⟩
  have hZns : (hComMulWordOfBitOTExecCutSource port).Tests hcomMulPartyPort port A_ns C
      mulPollEnv := ⟨hZppt, hZcost⟩
  have hAnsPPT := replyRetainAdv_isPPT port port (.inl ((0 : Fin 2), .queryCommit 0)) (.inl none)
  have hAnsCost := replyRetainAdv_cost port port (.inl ((0 : Fin 2), .queryCommit 0)) (.inl none)
  have hAnsNotSteady :=
    not_steady_replyRetainAdv port port (.inl ((0 : Fin 2), .queryCommit 0)) (.inl none)
  have hdummy := hComMulWordOfBitOT_execCut_dummy_witness hcap
  have hadm := hComMulWordOfBitOT_execCut_admissible_witness hcap port hD
  exact ⟨hD, hAnsNotSteady, fun h => hAnsNotSteady h.2,
    hdummy.carry C mulPollEnv hZD, hadm.carry C mulPollEnv hZD,
    execCap_hComMulWordProtocolOfBitOT_of_cost hcap hAnsPPT hAnsCost C mulPollEnv hZcost,
    hdummy.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex hcomMulIn)
      (fHComMulWord_isPPT (ComputableInPolyTime.unary_to_binary.comp hcap)).toProtocol hZD,
    isPPT_ideal_exec_hComMulWordOfBitOT_execCut hcap port hD.1 hD.2.requestCostBounded C hZD,
    isPPT_real_exec_hComMulWordOfBitOT_execCut hcap port hD.1 hD.2.requestCostBounded C hZD,
    isPPT_ideal_exec_hComMulWordOfBitOT_execCut hcap port hAnsPPT hAnsCost C hZns,
    isPPT_real_exec_hComMulWordOfBitOT_execCut hcap port hAnsPPT hAnsCost C hZns,
    hdummy.close C mulPollEnv hZD draw hdraw,
    hadm.close C mulPollEnv hZD draw hdraw⟩

/-- Asymptotic and concrete emulation over an arbitrary `control` port, at both growing capacity
`κ + 2` and degenerate capacity `0`. -/
private example {Q R : Type} (control : WordPort Q R) :
    let cap : ℕ → ℕ := fun κ => κ + 2
    Computational.EmulatesOn hcomMulPartyPort control
      (hComMulWordOfBitOTExecCutSource control) (hComMulExecCutTarget cap control)
      (hComMulWordProtocolOfBitOT cap) (fHComMulWord cap).toProtocol ∧
    Computational.ConcreteEmulates (hComMulWordOfBitOTExecCutCallSource control)
      (hComMulExecCutCallTarget cap control) (hComMulWordProtocolOfBitOT cap)
      (fHComMulWord cap).toProtocol (fun _ q => q) (hComMulOfBitOTTotalErr cap) ∧
    Computational.EmulatesOn hcomMulPartyPort control
      (hComMulWordOfBitOTExecCutSource control) (hComMulExecCutTarget (fun _ => 0) control)
      (hComMulWordProtocolOfBitOT fun _ => 0) (fHComMulWord fun _ => 0).toProtocol :=
  ⟨hComMulWordOfBitOT_emulatesOn_execCut_admissible (by realize_ppt) control,
    hComMulWordOfBitOT_execCut_concreteEmulates (by realize_ppt) control,
    hComMulWordOfBitOT_emulatesOn_execCut_admissible (.const 0) control⟩

/-- Asymptotic scaling and `C = {1}` incomparability on `scalePollEnv`: it has no constant
`requestCost` bound in either `κ` or `z`, is rejected by `hComMulOfBitOTSource` at `C = {1}`, and is
admitted by `hComMulWordOfBitOTExecCutSource` (both at `C = {1}` with `dummyAdversary` and across
all `C : Finset (Fin 2)` with non-dummy `doublingAdv` over `bitsPort`). -/
private example :
    let cap : ℕ → ℕ := fun κ => κ + 2
    let port := hComMulOfBitOTRealNetPort
    let D := dummyAdversary 2 HComMulOfBitOTRealQ HComMulOfBitOTRealR
    let S := hComMulWordSimOfBitOT cap
    let iE := WordInterface.exec hcomMulPartyPort port
    let Z : Environment 2 HComMulInput HComMulOutput HComMulOfBitOTRealQ HComMulOfBitOTRealR :=
      scalePollEnv
    (∀ K : ℕ, ¬ OracleComp.IsCostBounded iE.requestCost (Z (K + 1) []) K) ∧
    (∀ K : ℕ, ¬ OracleComp.IsCostBounded iE.requestCost
      (Z 0 (List.replicate (K + 1) false)) K) ∧
    ¬ (hComMulOfBitOTSource port).Tests hcomMulPartyPort port D {1} scalePollEnv ∧
    (hComMulWordOfBitOTExecCutSource port).Tests hcomMulPartyPort port D {1} scalePollEnv ∧
    (∀ C : Finset (Fin 2),
      (hComMulExecCutTarget cap bitsPort).Tests hcomMulPartyPort bitsPort
        (compSim S doublingAdv) C scalePollEnv) := by
  intro cap port D S iE Z
  have hcap : ComputableInPolyTime cap encUnary encUnary := by realize_ppt
  have hq1 : 1 ≤ iE.requestCost (.inr (.inl ((1 : Fin 2), .queryMul 0))) := Nat.le_add_left 1 _
  have hnot1 : ¬ ((0 : Fin 2) ∈ ({1} : Finset (Fin 2)) ∨ (1 : Fin 2) ∉ ({1} : Finset (Fin 2))) :=
    by decide
  refine ⟨fun K h => by
      have := le_of_scalePollEnv_isCostBounded hq1 h
      omega,
    fun K h => by
      have := le_of_scalePollEnv_isCostBounded hq1 h
      simp only [List.length_replicate] at this
      omega,
    fun h => h.2.elim hnot1 fun ⟨pZ, hpZ⟩ => by
      have hb := hpZ 0 (List.replicate (pZ.eval 0 + 1) false)
      rw [absorbAdversary_dummy] at hb
      have hle := le_of_scalePollEnv_isCostBounded (cost := fun _ => 1) le_rfl hb
      simp only [List.length_replicate] at hle
      omega,
    ⟨scalePollEnv_isPPT port, scalePollEnv_cost port⟩,
    fun C => (hComMulWordOfBitOT_execCut_admissible_witness hcap bitsPort
      ⟨doublingAdv_isPPT port, doublingAdv_steady port⟩).carry C scalePollEnv
      ⟨scalePollEnv_isPPT bitsPort, scalePollEnv_cost bitsPort⟩⟩

/-- Concrete call-budget and `q = 0` boundary checks on `scalePollEnv`, exercising
`hComMulWordOfBitOTExecCutCallSource`, `hComMulExecCutCallTarget`, and
`hComMulWordOfBitOT_execCut_concreteWitness` at `q = 2 * κ` under `draw κ = pure (encUnary κ)`,
the uncharged private-coin gap against `hComMulOfBitOTCallSource` at `C = {1}`, and the `q = 0`
boundary across `∅`, `{0}`, `{1}`, and `{0, 1}`. -/
private example :
    let cap : ℕ → ℕ := fun κ => κ + 2
    let port := hComMulOfBitOTRealNetPort
    let D := dummyAdversary 2 HComMulOfBitOTRealQ HComMulOfBitOTRealR
    let S := hComMulWordSimOfBitOT cap
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    let draw0 : Computational.Sampler := fun _ => pure []
    (∀ (C : Finset (Fin 2)) (κ : ℕ),
      (hComMulExecCutCallTarget cap port).tester κ (2 * κ) (compSim S D) C scalePollEnv draw ∧
      Game.advantage
        (Computational.sampled (exec (hComMulWordProtocolOfBitOT cap) D C scalePollEnv) draw κ)
        (Computational.sampled (exec (fHComMulWord cap).toProtocol (compSim S D) C scalePollEnv)
          draw κ) ≤ hComMulOfBitOTTotalErr cap κ (2 * κ)) ∧
    (∀ κ : ℕ, ¬ (hComMulOfBitOTCallSource port).tester κ (2 * κ) D {1} scalePollEnv draw) ∧
    ¬ (hComMulWordOfBitOTExecCutCallSource port).tester 1 0 D {1} scalePollEnv draw0 ∧
    (hComMulWordOfBitOTExecCutCallSource port).tester 1 0 D ∅ scalePollEnv draw0 ∧
    (hComMulWordOfBitOTExecCutCallSource port).tester 1 0 D {0} scalePollEnv draw0 ∧
    (hComMulWordOfBitOTExecCutCallSource port).tester 1 0 D {0, 1} scalePollEnv draw0 := by
  intro cap port D S draw draw0
  have hcap : ComputableInPolyTime cap encUnary encUnary := by realize_ppt
  have hZ (C : Finset (Fin 2)) :
      (hComMulWordOfBitOTExecCutSource port).Tests hcomMulPartyPort port D C scalePollEnv :=
    ⟨scalePollEnv_isPPT port, scalePollEnv_cost port⟩
  have hcw := hComMulWordOfBitOT_execCut_concreteWitness hcap port
    hComMulOfBitOTSource_eligible_dummy
  have hnot1 : ¬ ((0 : Fin 2) ∈ ({1} : Finset (Fin 2)) ∨ (1 : Fin 2) ∉ ({1} : Finset (Fin 2))) :=
    by decide
  refine ⟨fun C κ => ?_, fun κ h => ?_, fun h => ?_,
    ⟨hZ ∅, .inl (by decide)⟩, ⟨hZ {0}, .inl (by decide)⟩, ⟨hZ {0, 1}, .inl (by decide)⟩⟩
  · have htest : (hComMulWordOfBitOTExecCutCallSource port).tester κ (2 * κ) D C
        scalePollEnv draw := ⟨hZ C, .inr fun z hz => by
      rw [show draw κ = pure (encUnary κ) from rfl, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hz
      subst hz
      rw [absorbAdversary_dummy]
      simpa only [encUnary_apply, List.length_replicate, mul_one, two_mul] using
        scalePollEnv_isCostBounded (Q := HComMulOfBitOTRealQ) (R := HComMulOfBitOTRealR)
          (fun _ => 1) κ (encUnary κ)⟩
    exact ⟨hcw.carry κ (2 * κ) C scalePollEnv draw htest,
      hcw.bound κ (2 * κ) C scalePollEnv draw htest⟩
  · refine h.elim hnot1 fun hq => ?_
    have hb := hq (encUnary κ) (by simp [draw])
    rw [absorbAdversary_dummy] at hb
    have hle := le_of_scalePollEnv_isCostBounded (cost := fun _ => 1) le_rfl hb
    simp only [encUnary_apply, List.length_replicate] at hle
    omega
  · refine h.2.elim hnot1 fun hq => ?_
    have hb := hq [] (by simp [draw0])
    rw [absorbAdversary_dummy] at hb
    have hle := le_of_scalePollEnv_isCostBounded (cost := Sum.elim (fun _ => 0) (fun _ => 1))
      le_rfl hb
    simp only [List.length_nil, Sum.elim_inl] at hle
    omega

/-- Echo-doubling separation across all `C : Finset (Fin 2)` (#10521): uncapped
`hComMulOfBitOTSource`, `hComMulOfBitOTCallSource`, `hComMulTarget`, and `hComMulCallTarget` admit
`(doublingAdv, S, feedbackEnv)`, whereas `hComMulExecCutTarget` and `hComMulExecCutCallTarget`
reject `(S, feedbackEnv)`, the real execution lacks `ExecCap`, and both
`hComMulWordOfBitOTExecCutSource` and `hComMulWordOfBitOTExecCutCallSource` reject
`(doublingAdv, feedbackEnv)`. -/
private example (C : Finset (Fin 2)) :
    let cap : ℕ → ℕ := fun κ => κ + 2
    let A := doublingAdv (NetQ := HComMulOfBitOTCompNetQ) (NetR := HComMulOfBitOTCompNetR)
    let S := compSim (hComMulWordSimOfBitOT cap) A
    let draw0 : Computational.Sampler := fun _ => pure []
    (hComMulWordOfBitOTExecCutSource bitsPort).Eligible bitsPort A ∧
    (hComMulOfBitOTSource bitsPort).Tests hcomMulPartyPort bitsPort A C feedbackEnv ∧
    (hComMulOfBitOTCallSource bitsPort).tester 0 0 A C feedbackEnv draw0 ∧
    Computational.Witness hcomMulPartyPort bitsPort (hComMulOfBitOTSource bitsPort)
      (hComMulTarget (List Bool) (List Bool)) (hComMulWordProtocolOfBitOT cap)
      (fHComMulWord cap).toProtocol A S ∧
    (hComMulTarget (List Bool) (List Bool)).Tests hcomMulPartyPort bitsPort S C feedbackEnv ∧
    (hComMulCallTarget bitsPort).tester 0 0 S C feedbackEnv draw0 ∧
    ¬ (hComMulExecCutTarget cap bitsPort).Tests hcomMulPartyPort bitsPort S C feedbackEnv ∧
    ¬ (hComMulExecCutCallTarget cap bitsPort).tester 0 0 S C feedbackEnv draw0 ∧
    ¬ Computational.ExecCap hcomMulPartyPort hComMulOfBitOTCompNetPort bitsPort
      (hComMulWordProtocolOfBitOT cap) A C feedbackEnv ∧
    ¬ (hComMulWordOfBitOTExecCutSource bitsPort).Tests hcomMulPartyPort bitsPort A C feedbackEnv ∧
    ¬ (hComMulWordOfBitOTExecCutCallSource bitsPort).tester 0 0 A C feedbackEnv draw0 := by
  intro cap A S draw0
  have hcap : ComputableInPolyTime cap encUnary encUnary := by realize_ppt
  have hA : (hComMulWordOfBitOTExecCutSource bitsPort).Eligible bitsPort A :=
    ⟨doublingAdv_isPPT hComMulOfBitOTRealNetPort, doublingAdv_steady hComMulOfBitOTRealNetPort⟩
  have hpb := absorbAdversary_doublingAdv_feedbackEnv_polyBounded
    (NetQ := HComMulOfBitOTCompNetQ) (NetR := HComMulOfBitOTCompNetR) C
  have hrej : ¬ (hComMulExecCutTarget cap bitsPort).Tests hcomMulPartyPort bitsPort S C
      feedbackEnv := fun h =>
    not_adversaryCap_feedbackEnv C (fun _ w s => ⟨s, by
      simp only [S, A, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩) h.2.1
  have hrejReal : ¬ Computational.ExecCap hcomMulPartyPort hComMulOfBitOTCompNetPort bitsPort
      (hComMulWordProtocolOfBitOT cap) A C feedbackEnv := fun h =>
    not_adversaryCap_feedbackEnv C (fun _ _ s => ⟨s, rfl⟩) h.1
  have hrejSrc : ¬ (hComMulWordOfBitOTExecCutSource bitsPort).Tests hcomMulPartyPort bitsPort A C
      feedbackEnv := fun h =>
    hrej ((hComMulWordOfBitOT_execCut_admissible_witness hcap bitsPort hA).carry C feedbackEnv h)
  exact ⟨hA, ⟨feedbackEnv_isPPT, .inr ⟨0, hpb⟩⟩,
    .inr fun z _ => by simpa only [Polynomial.eval_zero] using hpb 0 z,
    hComMulWordOfBitOTWitness hcap bitsPort hA, ⟨feedbackEnv_isPPT, trivial⟩, trivial,
    hrej, hrej, hrejReal, hrejSrc, fun h => hrejSrc h.1⟩

/-- One-query environment polling honest party `1` on `.queryMul 0` and returning `r.isSome`. -/
private def pollMulOnceEnv : Environment 2 HComMulInput HComMulOutput
    HComMulOfBitOTRealQ HComMulOfBitOTRealR := fun _ _ => do
  let r ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl ((1 : Fin 2), .queryMul 0))
  pure r.isSome

private theorem pollMulOnceEnv_tests (C : Finset (Fin 2)) :
    (hComMulWordOfBitOTExecCutSource hComMulOfBitOTRealNetPort).Tests hcomMulPartyPort
      hComMulOfBitOTRealNetPort (dummyAdversary 2 _ _) C pollMulOnceEnv := by
  let port := hComMulOfBitOTRealNetPort
  let q₀ : Fin 2 × HComMulInput := ((1 : Fin 2), .queryMul 0)
  refine ⟨?_, ⟨fun _ => (hcomMulPartyPort.query q₀).length + 1, .const _, fun _ _ =>
    ((OracleComp.IsCostBounded.query
      (cost := (WordInterface.exec hcomMulPartyPort port).requestCost)
      (Sum.inr (Sum.inl q₀))).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono
      (Nat.add_zero _).le⟩⟩
  have _ := hcomMulPartyPort.replyDecoder.computableInPolyTime
  have hout : ComputableInPolyTime
      (fun p : EnvParam × List Bool => (hcomMulPartyPort.replyDecoder.decode p.2).isSome)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (isOraclePPTOn_mulPollTake_bind port id (by realize_ppt) (.inl ())
    (fun _ => hcomMulPartyPort.query q₀) (.const _) hout.isOraclePPTOn).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      simp only [pollMulOnceEnv, q₀, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, WordInterface.exec,
        WordInterface.sum, WordInterface.net, Sum.map_inl, Sum.elim_inl]
      rfl)

/-- Broken protocol that always returns `some .aborted` on every party input. -/
private def alwaysAbortMulProto :
    Protocol 2 HComMulInput HComMulOutput HComMulOfBitOTCompNetQ HComMulOfBitOTCompNetR :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl _ => fun s => pure (some .aborted, s)
        | .inr _ => fun s => pure (.inl .ack, s) }

/-- Non-vacuity of `hComMulWordOfBitOTExecCutSource`: `pollMulOnceEnv` with `dummyAdversary` at
`C = ∅` distinguishes `alwaysAbortMulProto` from `(fHComMulWord cap).toProtocol` with advantage `1`
against every simulator, refuting `EmulatesOn` into `hComMulExecCutTarget`. -/
private example (cap : ℕ → ℕ) :
    ¬ Computational.EmulatesOn hcomMulPartyPort hComMulOfBitOTRealNetPort
      (hComMulWordOfBitOTExecCutSource hComMulOfBitOTRealNetPort)
      (hComMulExecCutTarget cap hComMulOfBitOTRealNetPort)
      alwaysAbortMulProto (fHComMulWord cap).toProtocol := by
  intro hem
  obtain ⟨S, w⟩ := hem (dummyAdversary 2 _ _) hComMulOfBitOTSource_eligible_dummy
  have hdraw : IsPPTOn encUnary encBits (fun _ : ℕ => pure ([] : List Bool)) :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  have hneg := w.close ∅ pollMulOnceEnv (pollMulOnceEnv_tests ∅) (fun _ => pure []) hdraw
  have hreal (κ : ℕ) :
      (exec alwaysAbortMulProto (dummyAdversary 2 _ _) ∅ pollMulOnceEnv κ []).eval =
        PMF.pure true := by
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    have hstep (s : (corruptRouter ∅ (alwaysAbortMulProto κ ∅)).State) :
        (corruptRouter ∅ (alwaysAbortMulProto κ ∅)).runFrom (pollMulOnceEnv κ []) s =
          pure (true, s) := by
      dsimp only [pollMulOnceEnv]
      rw [Machine.runFrom_bind, Machine.runFrom_query,
        corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty _)]
      refine (pure_bind (m := ProbOracleComp OracleSpec.empty)
        (some HComMulOutput.aborted, s) _).trans ?_
      change (corruptRouter ∅ (alwaysAbortMulProto κ ∅)).runFrom (pure true) s = pure (true, s)
      rw [Machine.runFrom_pure]
    simp only [hstep, Machine.closeEval_pure, PMF.pure_map, PMF.bind_const]
  have hideal (κ : ℕ) :
      (exec (fHComMulWord cap).toProtocol S ∅ pollMulOnceEnv κ []).eval = PMF.pure false := by
    rw [eval_exec_fHComMulWord_eq]
    have hstep : ((HComMulState.init (cap κ) ∅).stepInput 1 (.queryMul 0)).1 = none := by
      simp [HComMulState.stepInput, HComMulState.init]
    simp only [exec, Machine.run, Machine.link, pollMulOnceEnv, execMachine, Machine.comp,
      liftAdversary, Machine.liftRight, IdealFunctionality.toProtocol, fHComMul, corruptRouter,
      Finset.notMem_empty, ↓dreduceIte, StateT.run, StateT.lift, ProbOracleComp.sample_pure,
      bind_pure_comp, map_pure, Machine.runFrom_query, Machine.runFrom_map,
      Machine.closeProgram_map, Machine.closeProgram_sample, pure_bind, ProbComp.eval_map]
    rw [PMF.map_comp]
    change PMF.map (fun _ => ((HComMulState.init (cap κ) ∅).stepInput 1 (.queryMul 0)).1.isSome)
      (S κ ∅).init.eval = PMF.pure false
    rw [hstep, Option.isSome_none]
    exact PMF.map_const _ false
  refine not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) ?_
  convert hneg using 1
  funext κ
  simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind, hreal κ, hideal κ,
    Game.advantage_pure_false, Game.succProbability, PMF.pure_apply, ↓reduceIte,
    ENNReal.toNNReal_one]

end CslibFrontierTests.Crypto.UCDummyAdversary.HComMulOfHCom2OTExecCutTests

/-! ### External tests for `HCom2WordExecCut` and `HCom2.PairSim` -/

namespace CslibFrontierTests.Crypto.UCDummyAdversary.HCom2WordExecCutTests

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open Cslib.ForMathlib (eventually_mul_add_one_pow_lt_pow)
open CslibFrontierTests.Crypto.UCDummyAdversary.HComMulOfHCom2OTExecCutTests
  (bitsPort computable_two_pow)
open scoped NNReal

private abbrev HCom2CompQ := MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)
private abbrev HCom2CompR := Empty ⊕ RoutedNetR HComOutput (Option HComOutput)
private abbrev HCom2RealQ := RoutedNetQ 2 HComInput HCom2CompQ
private abbrev HCom2RealR := RoutedNetR HComOutput HCom2CompR
private abbrev HComSubQ := RoutedNetQ 2 HComInput HComBackdoor
private abbrev HComSubR := RoutedNetR HComOutput (Option HComOutput)

/-! #### Interactive `(κ, z)`-scaling environment -/

/-- Interactive `(κ, z)`-scaling environment: polls party `1` on a linear-opening list of length
`κ + z.length`, commits for party `0` at slot `κ + z.length` with bit `z.headD false`, sends the
control query `mkQ κ z`, and returns `o.isSome || z.headD false`. -/
private def hcom2ScaleEnv {Q R : Type} (mkQ : ℕ → List Bool → Q) :
    Environment 2 HComInput HComOutput Q R := fun κ z => do
  let o ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R)
    (.inl ((1 : Fin 2), .queryOpen (List.replicate (κ + z.length) 0)))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R)
    (.inl ((0 : Fin 2), .commit (κ + z.length) (z.headD false)))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R) (.inr (mkQ κ z))
  pure (o.isSome || z.headD false)

private theorem computable_openRep_query {γ : Type} {encIn : γ ↪ List Bool}
    {len : γ → ℕ} (hlen : ComputableInPolyTime len encIn encUnary) :
    ComputableInPolyTime
      (fun x => hcomPartyPort.query ((1 : Fin 2), .queryOpen (List.replicate (len x) 0)))
      encIn encBits := by
  have hl : ComputableInPolyTime (fun x => List.replicate (len x) (0 : ℕ))
      encIn (encList encNat) := by realize_ppt
  have hi : ComputableInPolyTime (fun x => HComInput.queryOpen (List.replicate (len x) 0))
      encIn encHComInput :=
    (ComputableInPolyTime.bitsAppend (.const [true, true, true]) hl.encoding_comp).of_enc_eq
      fun _ => rfl
  exact ((ComputableInPolyTime.const (1 : Fin 2)).prod hi).encoding_comp

private theorem computable_commit_query {γ : Type} {encIn : γ ↪ List Bool}
    {id : γ → ℕ} {b : γ → Bool}
    (hid : ComputableInPolyTime id encIn encNat) (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x => hcomPartyPort.query ((0 : Fin 2), .commit (id x) (b x)))
      encIn encBits := by
  have hi : ComputableInPolyTime (fun x => HComInput.commit (id x) (b x)) encIn encHComInput :=
    (ComputableInPolyTime.bitsCons (.const false) (hid.prod hb).encoding_comp).of_enc_eq
      fun _ => rfl
  exact ((ComputableInPolyTime.const (0 : Fin 2)).prod hi).encoding_comp

private theorem hcom2ScaleEnv_isPPT {Q R : Type} (control : WordPort Q R)
    (mkQ : ℕ → List Bool → Q)
    (hmkQ : ComputableInPolyTime (fun p : ℕ × List Bool => control.query (mkQ p.1 p.2))
      (encProd encUnary encBits) encBits) :
    (hcom2ScaleEnv mkQ).IsPPT hcomPartyPort control := by
  let iE := WordInterface.exec hcomPartyPort control
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hlen : ComputableInPolyTime (fun e : EnvParam => e.secParam + e.aux.length)
      encEnvParam encUnary := by realize_ppt
  have hid : ComputableInPolyTime (fun e : EnvParam => e.secParam + e.aux.length)
      encEnvParam encNat := ComputableInPolyTime.unary_to_binary.comp hlen
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hpair : ComputableInPolyTime (fun e : EnvParam => (e.secParam, e.aux))
      encEnvParam (encProd encUnary encBits) := by realize_ppt
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_openRep_query hlen) hlim
  have hq₂ := (IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_commit_query hid hb) hlim).preprocess (.fst encEnvParam encBits)
  have hq₃ := (IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (hmkQ.comp hpair) hlim).preprocess (.fst encEnvParam encBits)
  have _ := hcomPartyPort.replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime
      (fun p : EnvParam × List Bool =>
        (hcomPartyPort.replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  let tail (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel Bool := do
    let _ ← List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : iE.Channel × List Bool => List Bool)
      (.inl (), hcomPartyPort.query ((0 : Fin 2),
        .commit (e.secParam + e.aux.length) (e.aux.headD false)))
    let _ ← List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : iE.Channel × List Bool => List Bool)
      (.inr (), control.query (mkQ e.secParam e.aux))
    pure ((hcomPartyPort.replyDecoder.decode w).isSome || e.aux.headD false)
  exact (hq₁.bind_with (second := tail) (hq₂.seq (hq₃.seq hfin.isOraclePPTOn))).congr
    fun e _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      simp only [hcom2ScaleEnv, tail, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
        Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
      rfl)

private theorem hcom2ScaleEnv_cost {Q R : Type} (control : WordPort Q R)
    (mkQ : ℕ → List Bool → Q)
    (hmkQ : ComputableInPolyTime (fun p : ℕ × List Bool => control.query (mkQ p.1 p.2))
      (encProd encUnary encBits) encBits) :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost
        (hcom2ScaleEnv (R := R) mkQ κ z) (B (κ, z)) := by
  have hlen : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + p.2.length)
      (encProd encUnary encBits) encUnary := by realize_ppt
  have hid : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + p.2.length)
      (encProd encUnary encBits) encNat := ComputableInPolyTime.unary_to_binary.comp hlen
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
      (encProd encUnary encBits) encBool := by realize_ppt
  have _ := computable_openRep_query hlen
  have _ := computable_commit_query hid hb
  exact ⟨fun p =>
      ((hcomPartyPort.query ((1 : Fin 2),
        .queryOpen (List.replicate (p.1 + p.2.length) 0))).length + 1) +
      (((hcomPartyPort.query ((0 : Fin 2),
        .commit (p.1 + p.2.length) (p.2.headD false))).length + 1) +
      (((control.query (mkQ p.1 p.2)).length + 1) + 0)),
    by realize_ppt, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

private theorem hcom2ScaleEnv_cost_gt {Q R : Type} (control : WordPort Q R)
    (mkQ : ℕ → List Bool → Q) (κ : ℕ) (z : List Bool) {B : ℕ} (hB : B ≤ κ + z.length) :
    ¬ OracleComp.IsCostBounded (WordInterface.exec hcomPartyPort control).requestCost
        (hcom2ScaleEnv (R := R) mkQ κ z) B := by
  intro hcost
  have hle := (OracleComp.IsCostBounded.liftBind_iff.mp hcost).1
  change (encProd (encFinEnum (Fin 2)) encHComInput
    ((1 : Fin 2), .queryOpen (List.replicate (κ + z.length) 0))).length + 1 ≤ B at hle
  have hlist : κ + z.length ≤ (encList encNat (List.replicate (κ + z.length) 0)).length := by
    simpa only [List.length_replicate] using
      length_le_length_encList encNat (List.replicate (κ + z.length) 0)
  have hq : (encList encNat (List.replicate (κ + z.length) 0)).length ≤
      (encProd (encFinEnum (Fin 2)) encHComInput
        ((1 : Fin 2), .queryOpen (List.replicate (κ + z.length) 0))).length := by
    enc_len [encHComInput_apply, encHComInput_toSum]
  omega

private def routedCtrlQ {NQ : Type} (κ : ℕ) (z : List Bool) : RoutedNetQ 2 HComInput NQ :=
  .inl ((0 : Fin 2), .commit κ (z.headD false))

private theorem computable_routedCtrlQ {NQ NR : Type} (compPort : WordPort NQ NR) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => (hcomPartyPort.sum compPort).query (routedCtrlQ p.1 p.2))
      (encProd encUnary encBits) encBits := by
  have hid : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
      (encProd encUnary encBits) encNat := by realize_ppt
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
      (encProd encUnary encBits) encBool := by realize_ppt
  exact ComputableInPolyTime.bitsCons (.const false) (computable_commit_query hid hb)

private def bitsCtrlQ (κ : ℕ) (z : List Bool) : List Bool :=
  List.replicate κ true ++ z

private theorem computable_bitsCtrlQ :
    ComputableInPolyTime (fun p : ℕ × List Bool => bitsPort.query (bitsCtrlQ p.1 p.2))
      (encProd encUnary encBits) encBits := by
  change ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 true ++ p.2)
    (encProd encUnary encBits) encBits
  realize_ppt

-- Genuine `(κ, z)`-scaling: `hcom2ScaleEnv` exceeds every constant `requestCost` bound in `κ` (at
-- `z = []`) and in `z` (at `κ = 0`), on both `hCom2RealNetPort` and `bitsPort`.
private example (B : ℕ) :
    ¬ OracleComp.IsCostBounded (WordInterface.exec hcomPartyPort hCom2RealNetPort).requestCost
        (hcom2ScaleEnv (R := HCom2RealR) routedCtrlQ B []) B ∧
    ¬ OracleComp.IsCostBounded (WordInterface.exec hcomPartyPort hCom2RealNetPort).requestCost
        (hcom2ScaleEnv (R := HCom2RealR) routedCtrlQ 0 (List.replicate B true)) B ∧
    ¬ OracleComp.IsCostBounded (WordInterface.exec hcomPartyPort bitsPort).requestCost
        (hcom2ScaleEnv (R := List Bool) bitsCtrlQ B []) B ∧
    ¬ OracleComp.IsCostBounded (WordInterface.exec hcomPartyPort bitsPort).requestCost
        (hcom2ScaleEnv (R := List Bool) bitsCtrlQ 0 (List.replicate B true)) B :=
  ⟨hcom2ScaleEnv_cost_gt hCom2RealNetPort routedCtrlQ B [] (by simp),
    hcom2ScaleEnv_cost_gt hCom2RealNetPort routedCtrlQ 0 (List.replicate B true) (by simp),
    hcom2ScaleEnv_cost_gt bitsPort bitsCtrlQ B [] (by simp),
    hcom2ScaleEnv_cost_gt bitsPort bitsCtrlQ 0 (List.replicate B true) (by simp)⟩

/-! #### Positive asymptotic, `RuntimeBudget`, and capacity-free checks -/

-- Positive non-vacuity for `hCom2WordProtocol` across all four static corruption sets `C` at
-- `cap κ = κ + 2` and exponential `cap κ = 2 ^ κ`, with `hcom2ScaleEnv` and growing sampler `1^κ`.
private example (C : Finset (Fin 2)) :
    let cap : ℕ → ℕ := fun κ => κ + 2
    let expCap : ℕ → ℕ := fun κ => 2 ^ κ
    let D := dummyAdversary 2 HCom2RealQ HCom2RealR
    let Z : Environment 2 HComInput HComOutput HCom2RealQ HCom2RealR := hcom2ScaleEnv routedCtrlQ
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (hCom2ExecCutSource hCom2RealNetPort).Eligible hCom2RealNetPort D ∧
    (hCom2BitOTExecCutTarget cap hCom2RealNetPort).Tests hcomPartyPort hCom2RealNetPort
      hCom2Sim C Z ∧
    (hCom2BitOTExecCutTarget cap hCom2RealNetPort).Tests hcomPartyPort hCom2RealNetPort
      (compSim hCom2Sim D) C Z ∧
    Computational.ExecCap hcomPartyPort hCom2CompNetPort hCom2RealNetPort
      (hCom2WordProtocol expCap) D C Z ∧
    IsPPT encBool (fun κ z => exec (fHCom2Word cap).toProtocol hCom2Sim C Z κ z) ∧
    IsPPT encBool (fun κ z =>
      exec (fHCom2Word expCap).toProtocol (compSim hCom2Sim D) C Z κ z) ∧
    IsPPT encBool (fun κ z => exec (hCom2WordProtocol expCap) D C Z κ z) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (hCom2WordProtocol cap) D C Z) draw κ)
      (Computational.sampled (exec (fHCom2Word cap).toProtocol hCom2Sim C Z) draw κ)) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (hCom2WordProtocol cap) D C Z) draw κ)
      (Computational.sampled (exec (fHCom2Word cap).toProtocol (compSim hCom2Sim D) C Z) draw κ)) :=
  by
  intro cap expCap D Z draw
  have hcap : ComputableInPolyTime cap encUnary encNat := by realize_ppt
  have hD : (hCom2ExecCutSource hCom2RealNetPort).Eligible hCom2RealNetPort D :=
    ⟨Adversary.isPPT_dummyAdversary 2 _, adversaryRequestCostBounded_dummyAdversary 2 _⟩
  have hZppt := hcom2ScaleEnv_isPPT hCom2RealNetPort routedCtrlQ
    (computable_routedCtrlQ hCom2CompNetPort)
  have hZcost := hcom2ScaleEnv_cost hCom2RealNetPort routedCtrlQ
    (computable_routedCtrlQ hCom2CompNetPort)
  have hZ : (hCom2ExecCutSource hCom2RealNetPort).Tests hcomPartyPort hCom2RealNetPort D C Z :=
    ⟨hZppt, hZcost⟩
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  have hdummy := hCom2Word_execCut_dummy_witness cap
  have hw := hCom2Word_execCut_witness cap hCom2RealNetPort hD
  have hPexp : ∀ j : Fin 2, (fHComWord j expCap).toProtocol.IsPPT hcomPartyPort hcomBackPort :=
    fun j => (fHComWord_isPPT j computable_two_pow).toProtocol
  exact ⟨hD, hdummy.carry C Z hZ, hw.carry C Z hZ,
    execCap_hCom2Hybrid_composeFamily_of_cost hPexp hD.1 hD.2 C Z hZcost,
    hdummy.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex hcomIn)
      (fHCom2Word_isPPT hcap).toProtocol hZ,
    isPPT_ideal_exec_fHCom2Word_compSim_of_cost computable_two_pow hCom2Sim_isPPT
      steadyAdversaryAdmissible_hCom2Sim.requestCostBounded hD.1 hD.2 C hZppt hZcost,
    isPPT_real_exec_hCom2Hybrid_composeFamily_of_cost hPexp hD.1 hD.2 C hZppt hZcost,
    hdummy.close C Z hZ draw hdraw, hw.close C Z hZ draw hdraw⟩

-- Concrete `RuntimeBudget`-indexed emulation (zero error, polynomial budget schedule) and
-- polymorphic control-port `ConcreteEmulates` / `EmulatesOn` for arbitrary `cap` (including `0` and
-- `2 ^ (2 ^ κ)`), plus zero-state rejection on both runtime profiles.
private example (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) (C : Finset (Fin 2))
    (A₀ : ExecAdversary 2 HComInput HComOutput HCom2CompQ HCom2CompR Q R)
    (S₀ : ExecAdversary 2 HComInput HComOutput HCom2Backdoor (Option HComOutput) Q R)
    (Z₀ : Environment 2 HComInput HComOutput Q R) (d₀ : Computational.Sampler) (κ₀ : ℕ) :
    let D := dummyAdversary 2 HCom2RealQ HCom2RealR
    let Z : Environment 2 HComInput HComOutput HCom2RealQ HCom2RealR := hcom2ScaleEnv routedCtrlQ
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      ∀ κ, (hCom2ExecCutRuntimeSource hCom2RealNetPort).tester κ (budget κ) D C Z draw ∧
        (hCom2ExecCutRuntimeTarget cap hCom2RealNetPort).tester κ (budget κ)
          (compSim hCom2Sim D) C Z draw ∧
        Game.advantage
          (Computational.sampled (exec (hCom2WordProtocol cap) D C Z) draw κ)
          (Computational.sampled (exec (fHCom2Word cap).toProtocol (compSim hCom2Sim D) C Z)
            draw κ) = 0) ∧
    Computational.ConcreteEmulates (hCom2ExecCutRuntimeSource control)
      (hCom2ExecCutRuntimeTarget cap control) (hCom2WordProtocol cap)
      (fHCom2Word cap).toProtocol (fun _ b => b) (fun _ _ => 0) ∧
    Computational.EmulatesOn hcomPartyPort control (hCom2ExecCutSource control)
      (hCom2BitOTExecCutTarget (fun _ => 0) control) (hCom2WordProtocol fun _ => 0)
      (fHCom2Word fun _ => 0).toProtocol ∧
    Computational.EmulatesOn hcomPartyPort control (hCom2ExecCutSource control)
      (hCom2BitOTExecCutTarget (fun κ => 2 ^ (2 ^ κ)) control)
      (hCom2WordProtocol fun κ => 2 ^ (2 ^ κ)) (fHCom2Word fun κ => 2 ^ (2 ^ κ)).toProtocol ∧
    ¬ (hCom2ExecCutRuntimeSource control).tester κ₀ ⟨⟨1, 0, 1⟩, ⟨1, 1, 1⟩, 0, 0⟩ A₀ C Z₀ d₀ ∧
    ¬ (hCom2ExecCutRuntimeSource control).tester κ₀ ⟨⟨1, 1, 1⟩, ⟨1, 0, 1⟩, 0, 0⟩ A₀ C Z₀ d₀ ∧
    ¬ (hCom2ExecCutRuntimeTarget cap control).tester κ₀ ⟨⟨1, 0, 1⟩, ⟨1, 1, 1⟩, 0, 0⟩ S₀ C Z₀ d₀ ∧
    ¬ (hCom2ExecCutRuntimeTarget cap control).tester κ₀ ⟨⟨1, 1, 1⟩, ⟨1, 0, 1⟩, 0, 0⟩ S₀ C Z₀ d₀ :=
  by
  intro D Z draw
  have hD : (hCom2ExecCutSource hCom2RealNetPort).Eligible hCom2RealNetPort D :=
    ⟨Adversary.isPPT_dummyAdversary 2 _, adversaryRequestCostBounded_dummyAdversary 2 _⟩
  have hZppt := hcom2ScaleEnv_isPPT hCom2RealNetPort routedCtrlQ
    (computable_routedCtrlQ hCom2CompNetPort)
  have hZcost := hcom2ScaleEnv_cost hCom2RealNetPort routedCtrlQ
    (computable_routedCtrlQ hCom2CompNetPort)
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZppt hdraw (fun _ => 0) (.const 0)
  have hcw := hCom2Word_execCut_concreteWitness cap hCom2RealNetPort hD
  refine ⟨⟨budget, hpoly, fun κ => ?_⟩,
    hCom2Word_execCut_concreteEmulates cap control,
    hCom2Word_emulatesOn_execCut (fun _ => 0) control,
    hCom2Word_emulatesOn_execCut (fun κ => 2 ^ (2 ^ κ)) control,
    fun ⟨_, _, h, _⟩ => Computational.not_withinEnvControlTime_zero_states h,
    fun ⟨_, _, _, h, _⟩ => Computational.not_withinSamplerControlTime_zero_states h,
    fun ⟨_, _, h, _⟩ => Computational.not_withinEnvControlTime_zero_states h,
    fun ⟨_, _, _, h, _⟩ => Computational.not_withinSamplerControlTime_zero_states h⟩
  have ht : (hCom2ExecCutRuntimeSource hCom2RealNetPort).tester κ (budget κ) D C Z draw :=
    ⟨hZcost, Nat.zero_le _, hrun κ⟩
  exact ⟨ht, hcw.carry κ (budget κ) C Z draw ht,
    le_antisymm (hcw.bound κ (budget κ) C Z draw ht) zero_le⟩

-- Capacity-free caps (including `2 ^ (2 ^ κ)`), arbitrary-predicate environment `Zg` (no
-- `Environment.IsPPT`), unary non-computability of `2 ^ κ`, and `¬ Machine.IsReplyBounded` for
-- `fHCom2Word cap`.
private example (cap : ℕ → ℕ) (g : ℕ → Bool) (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 HCom2RealQ HCom2RealR
    let Zg : Environment 2 HComInput HComOutput HCom2RealQ HCom2RealR := fun κ _ => pure (g κ)
    Computational.ProtocolCap hcomPartyPort hcom2BackPort (fHCom2Word cap).toProtocol
      hCom2Sim C Zg ∧
    Computational.ExecCap hcomPartyPort hcom2BackPort hCom2RealNetPort
      (fHCom2Word fun κ => 2 ^ (2 ^ κ)).toProtocol hCom2Sim C Zg ∧
    Computational.ExecCap hcomPartyPort hcom2BackPort hCom2RealNetPort
      (fHCom2Word cap).toProtocol (compSim hCom2Sim D) C Zg ∧
    Computational.ExecCap hcomPartyPort hCom2CompNetPort hCom2RealNetPort
      (hCom2WordProtocol fun κ => 2 ^ (2 ^ κ)) D C Zg ∧
    ¬ ComputableInPolyTime (fun κ : ℕ => 2 ^ κ) encUnary encUnary ∧
    ¬ Machine.IsReplyBounded (fHCom2Word cap).toProtocol WordInterface.empty
      (WordInterface.protocol hcomPartyPort hcom2BackPort) := by
  intro D Zg
  have hZg : HasPolyRequestCost hcomPartyPort hCom2RealNetPort Zg :=
    ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩
  have hDppt := Adversary.isPPT_dummyAdversary 2 hCom2RealNetPort
  have hDcost := adversaryRequestCostBounded_dummyAdversary 2 hCom2RealNetPort
  have hScost := steadyAdversaryAdmissible_hCom2Sim.requestCostBounded
  have hnoExp : ¬ ComputableInPolyTime (fun κ : ℕ => 2 ^ κ) encUnary encUnary := by
    intro h
    obtain ⟨c, d, hcd⟩ := h.polyBounded_length.exists_le
    obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
      (eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
    have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
    have hle : 2 ^ κ ≤ c * (κ + 1) ^ d := by
      simpa only [encUnary_apply, List.length_replicate] using hcd κ
    omega
  have hnoRB : ¬ Machine.IsReplyBounded (fHCom2Word cap).toProtocol WordInterface.empty
      (WordInterface.protocol hcomPartyPort hcom2BackPort) := by
    rintro ⟨bound, _, hbound⟩
    let p : PPTParam 2 := ⟨0, 0, ∅⟩
    let ids : List ℕ := List.replicate (bound p + 1) 0
    let b0 : HComWordState := { cap := cap 0, opened := [(ids, false)], openDelivered := [ids] }
    let st : HCom2WordState := ⟨b0, b0⟩
    have hrun : (((fHCom2Word cap).toProtocol 0 ∅).handle
        (.inl ((1 : Fin 2), .queryOpen ids))).run st =
        pure (some (.openedLin ids false), st) := by
      simp [fHCom2Word, IdealFunctionality.toProtocol, StateT.run, HCom2WordState.stepInput,
        HCom2WordState.bank, HComWordState.stepReceiver, st, b0]
    have hmem : (some (HComOutput.openedLin ids false), st) ∈ OracleComp.support
        (ProbOracleComp.lowerWith WordInterface.empty 0
          ((((fHCom2Word cap).toProtocol 0 ∅).handle
            (.inl ((1 : Fin 2), .queryOpen ids))).run st)) := by
      rw [hrun]
      exact (OracleComp.supportWith_pure _ _).ge rfl
    have hle : (hcomPartyPort.reply (some (.openedLin ids false))).length ≤ bound p :=
      hbound p (.inl ((1 : Fin 2), .queryOpen ids)) st _ hmem
    have hlen : bound p + 1 ≤ (encList encNat ids).length := by
      simpa only [ids, List.length_replicate] using length_le_length_encList encNat ids
    have hout : (encList encNat ids).length ≤
        (encSilentOption encHComOutput (some (.openedLin ids false))).length := by
      enc_len [encHComOutput_apply, encHComOutput_toSum]
    change (encSilentOption encHComOutput (some (.openedLin ids false))).length ≤ bound p at hle
    omega
  exact ⟨protocolCap_fHCom2Word cap C Zg
      (hasPolyRequestCost_absorbAdversary hcomPartyPort hCom2IdealNetPort hCom2RealNetPort
        hScost C Zg hZg),
    execCap_fHCom2Word_of_cost _ hCom2Sim_isPPT hScost C Zg hZg,
    execCap_fHCom2Word_compSim_of_cost cap hCom2Sim_isPPT hScost hDppt hDcost C Zg hZg,
    execCap_hCom2WordProtocol_of_cost _ hDppt hDcost C Zg hZg, hnoExp, hnoRB⟩

/-! #### Non-steady forwarding adversary/simulator (failing `SteadyAdversaryAdmissible`) -/

/-- Stateful forwarding adversary that behaves identically to `dummyAdversary` on replies while
retaining the latest encoded network reply in its state (so it is strict PPT and
`AdversaryRequestCostBounded`, yet fails `SteadyAdversaryAdmissible` whenever `R` is infinite). -/
private def stashForwardAdv {Q R : Type} (net : WordPort Q R) : Adversary 2 Q R Q R :=
  fun _ _ =>
    { State := List Bool
      init := pure []
      handle := fun q _ => (fun r => (r, net.reply r)) <$> queryNet q }

private theorem stashForwardAdv_isPPT {Q R : Type} (net : WordPort Q R) :
    (stashForwardAdv net).IsPPT net net := by
  let iN := WordInterface.net net
  let EArg := encHandlerCall (encPPTParam 2) (encFinite iN.Channel) encBits
  obtain ⟨bound, hbound, hle⟩ := iN.exists_polyBounded_reply_take (n := 2)
  have hdec := net.queryDecoder.computableInPolyTime.encoding_comp
  have hreq : ComputableInPolyTime
      (fun x : PPTParam 2 × (iN.Channel × List Bool) × List Bool =>
        net.query (net.queryDecoder.decode x.2.1.2)) EArg encBits :=
    hdec.comp (by
      unfold EArg encHandlerCall
      fun_prop)
  have hq := iN.isOraclePPTOn_lowerWith_query (input := EArg)
    (query := fun x => net.queryDecoder.decode x.2.1.2)
    (limit := fun x => x.1.replyBound) (.const _) hreq (by
      unfold EArg encHandlerCall
      fun_prop)
  refine ⟨{ codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
            init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
            handle := (hq.map (f := fun w => (w, w))
              ((ComputableInPolyTime.id' (encIn := encBits)).prod .id')).of_eq fun _ => ?_
            normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
            growth := fun p _ => bound p
            growth_poly := hbound.comp
              (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
            preserve := fun p req _ _ hy => ?_ }⟩
  · dsimp only [wordHandle, stashForwardAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map, Functor.map_map]
    rfl
  · dsimp only [wordHandle, stashForwardAdv, StateT.run] at hy
    rw [ProbOracleComp.lowerWith_map, Functor.map_map] at hy
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound _ hr
    have hb := hle p (net.queryDecoder.decode req.2) u
    rw [List.take_of_length_le hu] at hb
    exact hb.trans (Nat.le_add_left _ _)

private theorem stashForwardAdv_cost {Q R : Type} (net : WordPort Q R) :
    AdversaryRequestCostBounded net net (stashForwardAdv net) := by
  have hB : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool => (net.query (net.queryDecoder.decode x.2)).length + 1)
      (encProd (encPPTParam 2) encBits) encUnary := by
    have _ := net.queryDecoder.computableInPolyTime.encoding_comp
    realize_ppt
  exact ⟨fun _ w => (net.query (net.queryDecoder.decode w)).length + 1, hB.polyBounded,
    fun _ _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩

private theorem not_steady_stashForwardAdv {NQ NR : Type} (compPort : WordPort NQ NR) :
    ¬ SteadyAdversaryAdmissible (hcomPartyPort.sum compPort) (hcomPartyPort.sum compPort)
        (stashForwardAdv (hcomPartyPort.sum compPort)) := by
  let net := hcomPartyPort.sum compPort
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let s₀ : (stashForwardAdv net 0 ∅).State := ([] : List Bool)
  let r (k : ℕ) : RoutedNetR HComOutput NR := .inl (some (.committed k))
  let st (k : ℕ) : (stashForwardAdv net 0 ∅).State := net.reply (r k)
  let req : (WordInterface.net net).Channel × List Bool := ((), [])
  refine Set.infinite_of_injective_forall_mem (f := fun k => (cert.codec 0 ∅).enc (st k))
    (fun _ _ h => HComOutput.committed.inj (Option.some.inj (Sum.inl.inj
      (net.reply.injective ((cert.codec 0 ∅).enc.injective h))))) (fun k => ?_)
    (List.finite_length_le Bool (((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ []))
  let lim := (net.reply (r k)).length
  have hmem : (net.reply (r k), (cert.codec 0 ∅).enc (st k)) ∈ OracleComp.support
      (wordHandle (stashForwardAdv net) (WordInterface.net net) (WordInterface.net net)
        cert.codec ⟨0, lim, ∅⟩ req ((cert.codec 0 ∅).enc s₀)) := by
    rw [wordHandle, WordCodec.decode_enc]
    dsimp only [stashForwardAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨r k,
      (WordInterface.net net).mem_support_lowerWith_query _ (r k) lim le_rfl, rfl⟩
  exact (cert.preserve ⟨0, lim, ∅⟩ req s₀ _ hmem).trans
    (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ lim []) _)

private theorem stashForwardAdv_selfWitness (sender : Fin 2) (cap : ℕ → ℕ) :
    Computational.Witness hcomPartyPort (hcomPartyPort.sum hcomBackPort)
      ⟨hcomPartyPort.sum hcomBackPort, fun _ => True, fun _ _ _ => True⟩
      (Computational.Profile.all (hcomPartyPort.sum hcomBackPort))
      (fHComWord sender cap).toProtocol (fHComWord sender cap).toProtocol
      (dummyAdversary 2 _ _) (stashForwardAdv (hcomPartyPort.sum hcomBackPort)) where
  eligible := ⟨stashForwardAdv_isPPT _, trivial⟩
  carry _ _ h := h
  close C Z _ := Computational.Close.of_eval_eq fun κ z => by
    let net := hcomPartyPort.sum hcomBackPort
    let M := liftAdversary (n := 2) (In := HComInput) (Out := HComOutput)
      (stashForwardAdv net κ C)
    have hrun : ∀ {α : Type} (prog : ProbOracleComp (execSpec 2 HComInput HComOutput
        HComSubQ HComSubR) α) (s : M.State), Prod.fst <$> M.runFrom prog s = prog := by
      intro α prog
      induction prog with
      | pure a =>
        intro s
        exact (congrArg (Prod.fst <$> ·) (M.runFrom_pure a s)).trans (map_pure _ _)
      | liftBind op cont ih =>
        intro s
        have hstep : ∃ f : _ → M.State,
            M.runFrom (OracleComp.query op) s = (fun r => (r, f r)) <$> OracleComp.query op := by
          rcases op with k | (pq | q)
          · exact ⟨fun _ => s, (M.runFrom_query_inl k s).trans
              (congrArg _ (OracleComp.substitute_query _ k))⟩
          · exact ⟨fun _ => s, (M.runFrom_query (.inl pq) s).trans
              (liftAdversary_handle_inl _ pq s)⟩
          · exact ⟨fun r => net.reply r, (M.runFrom_query (.inr q) s).trans
              ((Machine.liftRightProgram_map (partySpec 2 HComInput HComOutput) _ _).trans
                (congrArg _ (Machine.liftRightProgram_query _ q)))⟩
        obtain ⟨f, hf⟩ := hstep
        change Prod.fst <$> M.runFrom (OracleComp.query op >>= cont) s =
          OracleComp.query op >>= cont
        rw [Machine.runFrom_bind, map_bind, hf, bind_map_left]
        exact congrArg (OracleComp.query op >>= ·) (funext fun r => ih r (f r))
    have habs : absorbAdversary C (stashForwardAdv net) Z κ z = Z κ z := by
      change ProbOracleComp.sample (pure ([] : List Bool)) >>=
        (fun s => Prod.fst <$> M.runFrom (Z κ z) s) = Z κ z
      rw [ProbOracleComp.sample_pure, pure_bind]
      exact hrun (Z κ z) []
    rw [exec_eq_exec_dummy _ (stashForwardAdv net)]
    exact congrArg (fun p => (exec (fHComWord sender cap).toProtocol (dummyAdversary 2 _ _)
      C (fun _ _ => p) κ z).eval) habs.symm

-- Non-steady `stashForwardAdv` fails `SteadyAdversaryAdmissible` (and is rejected by
-- `hCom2BitOTExecCutSource`), yet is eligible for `hCom2ExecCutSource` and
-- `hCom2ExecCutRuntimeSource` and accepted by all cap, emulation, and closed output-law theorems
-- (including `hCom2BitOTSimWord` via `execCap_fHCom2Word_compSim_of_cost` and
-- `isPPT_ideal_exec_fHCom2Word_compSim_of_cost`).
private example (cap : ℕ → ℕ) (C : Finset (Fin 2)) :
    let linCap : ℕ → ℕ := fun κ => κ + 2
    let expCap : ℕ → ℕ := fun κ => 2 ^ κ
    let A := stashForwardAdv hCom2RealNetPort
    let S := stashForwardAdv hCom2IdealNetPort
    let Ab := stashForwardAdv hCom2BitOTRoutedNetPort
    let Z : Environment 2 HComInput HComOutput HCom2RealQ HCom2RealR := hcom2ScaleEnv routedCtrlQ
    let Zb := hcom2ScaleEnv (R := RoutedNetR HComOutput HCom2BitOTCompNetR)
      (routedCtrlQ (NQ := HCom2BitOTCompNetQ))
    let Zi := hcom2ScaleEnv (R := RoutedNetR HComOutput (Option HComOutput))
      (routedCtrlQ (NQ := HCom2Backdoor))
    ¬ SteadyAdversaryAdmissible hCom2RealNetPort hCom2RealNetPort A ∧
    ¬ SteadyAdversaryAdmissible hCom2IdealNetPort hCom2IdealNetPort S ∧
    ¬ (hCom2BitOTExecCutSource hCom2BitOTRoutedNetPort).Eligible hCom2BitOTRoutedNetPort Ab ∧
    (hCom2ExecCutSource hCom2RealNetPort).Eligible hCom2RealNetPort A ∧
    (hCom2ExecCutRuntimeSource hCom2RealNetPort).adversary A ∧
    (hCom2BitOTExecCutTarget cap hCom2RealNetPort).Tests hcomPartyPort hCom2RealNetPort
      (compSim hCom2Sim A) C Z ∧
    Computational.ExecCap hcomPartyPort hcom2BackPort hCom2IdealNetPort
      (fHCom2Word cap).toProtocol S C Zi ∧
    Computational.ExecCap hcomPartyPort hCom2CompNetPort hCom2RealNetPort
      (hCom2WordProtocol cap) A C Z ∧
    Computational.ExecCap hcomPartyPort hcom2BackPort hCom2BitOTRoutedNetPort
      (fHCom2Word linCap).toProtocol (compSim (hCom2BitOTSimWord linCap) Ab) C Zb ∧
    IsPPT encBool (fun κ z =>
      exec (fHCom2Word expCap).toProtocol (compSim hCom2Sim A) C Z κ z) ∧
    IsPPT encBool (fun κ z =>
      exec (fHCom2Word linCap).toProtocol (compSim (hCom2BitOTSimWord linCap) Ab) C Zb κ z) ∧
    IsPPT encBool (fun κ z => exec (hCom2WordProtocol expCap) A C Z κ z) := by
  intro linCap expCap A S Ab Z Zb Zi
  have hlin : ComputableInPolyTime linCap encUnary encUnary := by realize_ppt
  have hA : (hCom2ExecCutSource hCom2RealNetPort).Eligible hCom2RealNetPort A :=
    ⟨stashForwardAdv_isPPT _, stashForwardAdv_cost _⟩
  have hZppt := hcom2ScaleEnv_isPPT hCom2RealNetPort routedCtrlQ
    (computable_routedCtrlQ hCom2CompNetPort)
  have hZcost := hcom2ScaleEnv_cost hCom2RealNetPort routedCtrlQ
    (computable_routedCtrlQ hCom2CompNetPort)
  have hZbppt := hcom2ScaleEnv_isPPT hCom2BitOTRoutedNetPort routedCtrlQ
    (computable_routedCtrlQ (hCom2CompNetPortOf hComBitOTRealNetPort))
  have hZbcost := hcom2ScaleEnv_cost hCom2BitOTRoutedNetPort routedCtrlQ
    (computable_routedCtrlQ (hCom2CompNetPortOf hComBitOTRealNetPort))
  have hZicost := hcom2ScaleEnv_cost hCom2IdealNetPort routedCtrlQ
    (computable_routedCtrlQ hcom2BackPort)
  have hAbP := stashForwardAdv_isPPT hCom2BitOTRoutedNetPort
  have hAbC := stashForwardAdv_cost hCom2BitOTRoutedNetPort
  exact ⟨not_steady_stashForwardAdv hCom2CompNetPort,
    not_steady_stashForwardAdv hcom2BackPort,
    fun h => not_steady_stashForwardAdv (hCom2CompNetPortOf hComBitOTRealNetPort) h.2,
    hA, hA, (hCom2Word_execCut_witness cap hCom2RealNetPort hA).carry C Z ⟨hZppt, hZcost⟩,
    execCap_fHCom2Word_of_cost cap (stashForwardAdv_isPPT _) (stashForwardAdv_cost _) C Zi hZicost,
    execCap_hCom2WordProtocol_of_cost cap hA.1 hA.2 C Z hZcost,
    execCap_fHCom2Word_compSim_of_cost linCap (hCom2BitOTSimWord_isPPT hlin)
      (adversaryRequestCostBounded_hCom2BitOTSimWord linCap) hAbP hAbC C Zb hZbcost,
    isPPT_ideal_exec_fHCom2Word_compSim_of_cost computable_two_pow hCom2Sim_isPPT
      steadyAdversaryAdmissible_hCom2Sim.requestCostBounded hA.1 hA.2 C hZppt hZcost,
    isPPT_ideal_exec_fHCom2Word_compSim_of_cost (ComputableInPolyTime.unary_to_binary.comp hlin)
      (hCom2BitOTSimWord_isPPT hlin) (adversaryRequestCostBounded_hCom2BitOTSimWord linCap)
      hAbP hAbC C hZbppt hZbcost,
    isPPT_real_exec_hCom2Hybrid_composeFamily_of_cost
      (fun j => (fHComWord_isPPT j computable_two_pow).toProtocol) hA.1 hA.2 C hZppt hZcost⟩

-- Two-session and single-direction `hCom2Hybrid` composition: (1) provably non-steady
-- `stashForwardAdv` at exponential `cap κ = 2 ^ κ` (where `HCom2WordRealize`'s
-- `SteadyAdversaryAdmissible` premise fails), and (2) `hComProtocol0Word` / `hComSim0Word` over
-- `fotFixedLen` at `cap κ = κ + 2`, with closed strict-PPT ideal and real output laws.
private example (C : Finset (Fin 2)) :
    let expCap : ℕ → ℕ := fun κ => 2 ^ κ
    let linCap : ℕ → ℕ := fun κ => κ + 2
    let subPort := hcomPartyPort.sum hcomBackPort
    let S₀ := stashForwardAdv subPort
    let S : Fin 2 → _ := fun _ => S₀
    let Z : Environment 2 HComInput HComOutput HCom2RealQ HCom2RealR := hcom2ScaleEnv routedCtrlQ
    let otPort := hCom2RealNetPortOf hComCompNetPort
    let Zot := hcom2ScaleEnv
      (R := RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput HComCompNetR))
      (routedCtrlQ (NQ := MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComCompNetQ)))
    let P0 : Fin 2 → Protocol 2 HComInput HComOutput HComCompNetQ HComCompNetR :=
      ![hComProtocol0Word linCap,
        (hComProtocol0Word linCap).embedPair (1 : Fin 2) (0 : Fin 2) (by decide)]
    let Sot := compSim hCom2Sim (multiHybridSim
      ![hComSim0Word linCap,
        embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide) (hComSim0Word linCap)])
    ¬ SteadyAdversaryAdmissible subPort subPort S₀ ∧
    AdversaryRequestCostBounded hCom2RealNetPort hCom2RealNetPort (multiHybridSim S) ∧
    (Computational.Profile.execCut hcomPartyPort hCom2CompNetPort hCom2RealNetPort
      (hCom2WordProtocol expCap)).Tests hcomPartyPort hCom2RealNetPort (multiHybridSim S) C Z ∧
    (hCom2BitOTExecCutTarget expCap hCom2RealNetPort).Tests hcomPartyPort hCom2RealNetPort
      (compSim hCom2Sim (multiHybridSim S)) C Z ∧
    (hCom2BitOTExecCutTarget expCap hCom2RealNetPort).Tests hcomPartyPort hCom2RealNetPort
      (compSim hCom2Sim
        (multiHybridSim ![S₀, embedDummySim (1 : Fin 2) (0 : Fin 2) (by decide) S₀])) C Z ∧
    IsPPT encBool (fun κ z =>
      exec (fHCom2Word expCap).toProtocol (compSim hCom2Sim (multiHybridSim S)) C Z κ z) ∧
    (hCom2BitOTExecCutTarget linCap otPort).Tests hcomPartyPort otPort Sot C Zot ∧
    IsPPT encBool (fun κ z =>
      exec (composeFamily hCom2Hybrid P0) (dummyAdversary 2 _ _) C Zot κ z) := by
  intro expCap linCap subPort S₀ S Z otPort Zot P0 Sot
  have hlin : ComputableInPolyTime linCap encUnary encUnary := by realize_ppt
  have hlinNat := ComputableInPolyTime.unary_to_binary.comp hlin
  have hS₀c := stashForwardAdv_cost subPort
  have hSpair := adversaryRequestCostBounded_hCom2_multiHybridSim hcomBackPort S (fun _ => hS₀c)
  have hZppt := hcom2ScaleEnv_isPPT hCom2RealNetPort routedCtrlQ
    (computable_routedCtrlQ hCom2CompNetPort)
  have hZcost := hcom2ScaleEnv_cost hCom2RealNetPort routedCtrlQ
    (computable_routedCtrlQ hCom2CompNetPort)
  have hZ : (hCom2CostBoundedSource hcomBackPort).Tests hcomPartyPort hCom2RealNetPort
      (dummyAdversary 2 _ _) C Z := ⟨hZppt, trivial, hZcost⟩
  have w1 := hCom2Hybrid_compose_execCut_dummyWitness hcomBackPort computable_two_pow
    (fun j => (fHComWord j expCap).toProtocol) S (fHComWord_isPPT 1 computable_two_pow).toProtocol
    (fun _ => hS₀c) (stashForwardAdv_selfWitness 0 expCap) (stashForwardAdv_selfWitness 1 expCap)
  have w2 := hCom2Hybrid_compose_fHCom2Word_execCut_dummyWitness hcomBackPort computable_two_pow
    (fun j => (fHComWord j expCap).toProtocol) S (fHComWord_isPPT 1 computable_two_pow).toProtocol
    (fun _ => hS₀c) (stashForwardAdv_selfWitness 0 expCap) (stashForwardAdv_selfWitness 1 expCap)
  have w3 := hCom2Hybrid_of_hCom0_execCut_dummyWitness hcomBackPort computable_two_pow
    (fHComWord 0 expCap).toProtocol S₀ (fHComWord_isPPT 0 computable_two_pow).toProtocol
    hS₀c (stashForwardAdv_selfWitness 0 expCap)
  have hπ0 := hComProtocol0Word_isPPT hlin
  have wot := hCom2Hybrid_of_hCom0_execCut_dummyWitness hComCompNetPort hlinNat
    (hComProtocol0Word linCap) (hComSim0Word linCap) hπ0
    (steadyAdversaryAdmissible_hComSim0Word hlin).requestCostBounded (hComWordDummyWitness hlin)
  have hZotP := hcom2ScaleEnv_isPPT otPort routedCtrlQ
    (computable_routedCtrlQ (hCom2CompNetPortOf hComCompNetPort))
  have hZotC := hcom2ScaleEnv_cost otPort routedCtrlQ
    (computable_routedCtrlQ (hCom2CompNetPortOf hComCompNetPort))
  obtain ⟨cert0⟩ := hπ0
  have hP0 : ∀ j, (P0 j).IsPPT hcomPartyPort hComCompNetPort :=
    Fin.forall_fin_two.mpr ⟨⟨cert0⟩, ⟨cert0.embedPair (1 : Fin 2) (0 : Fin 2) (by decide)⟩⟩
  exact ⟨not_steady_stashForwardAdv hcomBackPort, hSpair,
    w1.carry C Z hZ, w2.carry C Z hZ, w3.carry C Z hZ,
    isPPT_ideal_exec_fHCom2Word_compSim_of_cost computable_two_pow hCom2Sim_isPPT
      steadyAdversaryAdmissible_hCom2Sim.requestCostBounded w1.eligible.1 hSpair C hZppt hZcost,
    wot.carry C Zot ⟨hZotP, trivial, hZotC⟩,
    isPPT_real_exec_hCom2Hybrid_composeFamily_of_cost hP0
      (Adversary.isPPT_dummyAdversary 2 otPort)
      (adversaryRequestCostBounded_dummyAdversary 2 otPort) C hZotP hZotC⟩

/-! #### Echo-doubling separation from uncapped `hCom2Source` / `hCom2Target` (`#10521`) -/

private def hcom2DoublingAdv :
    ExecAdversary 2 HComInput HComOutput HCom2CompQ HCom2CompR (List Bool) (List Bool) :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle w _ := pure (w ++ w, PUnit.unit) }

private theorem hcom2DoublingAdv_eligible :
    (hCom2ExecCutSource bitsPort).Eligible bitsPort hcom2DoublingAdv := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2) EArg encBits := by
    unfold EArg encHandlerCall
    fun_prop
  exact ⟨⟨{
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
      exact le_rfl }⟩,
    ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩⟩

private def hcom2FeedbackEnv : Environment 2 HComInput HComOutput (List Bool) (List Bool) :=
  fun κ _ => do
    let _ ← OracleComp.iterate (κ + 1)
      (fun w => ProbOracleComp.query (spec := execSpec 2 _ _ (List Bool) (List Bool)) (.inr w))
      [true]
    pure true

private theorem hcom2FeedbackEnv_isPPT : hcom2FeedbackEnv.IsPPT hcomPartyPort bitsPort := by
  let iE := WordInterface.exec hcomPartyPort bitsPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : iE.Channel × List Bool => List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits)
      (hlim.comp (.fst encEnvParam encBits))
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1)
    (by fun_prop) (ComputableInPolyTime.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun _ _ _ hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [hcom2FeedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem hcom2_two_pow_le_of_repliesFitOn {ιI : Type} {I : ιI → Type}
    {iI : WordInterface I}
    {M : Machine I (execSpec 2 HComInput HComOutput (List Bool) (List Bool))}
    (hM : ∀ w s, (M.handle (.inr w)).run s = pure (w ++ w, s)) {L : ℕ}
    (cont : List Bool → ProbOracleComp (execSpec 2 HComInput HComOutput (List Bool) (List Bool))
      Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec hcomPartyPort bitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec 2 HComInput HComOutput (List Bool) (List Bool)) (.inr u)) w >>=
          cont) s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := execSpec 2 HComInput HComOutput
      (List Bool) (List Bool)) (.inr w) >>= _) = prog at hfit
    cases hfit with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      have hmem : ((w ++ w, s), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hM w s]
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hlen : (w ++ w).length ≤ L := fits _ hmem
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa [two_mul] using hlen
      · have h := ih hk (w ++ w) (next _ hmem)
        rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
        exact h

private theorem not_adversaryCap_hcom2FeedbackEnv {NQ NR : Type} {net : WordPort NQ NR}
    {S : Adversary 2 (List Bool) (List Bool) NQ NR} (C : Finset (Fin 2))
    (hS : ∀ κ w s, ((S κ C).handle w).run s = pure (w ++ w, s)) :
    ¬ Computational.AdversaryCap hcomPartyPort net bitsPort S C hcom2FeedbackEnv := by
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
  have h := hcom2_two_pow_le_of_repliesFitOn (M := liftAdversary (S κ C)) (fun w s => by
      have hs := hS κ w s
      dsimp only [liftAdversary, Machine.liftRight, StateT.run] at hs ⊢
      rw [hs, Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

-- Asymptotic `#10521` separation across arbitrary `cap` and `C`: uncapped `hCom2Source` and
-- `hCom2Target` admit `(hcom2DoublingAdv, compSim hCom2Sim hcom2DoublingAdv, hcom2FeedbackEnv)`,
-- whereas `hCom2BitOTExecCutTarget`, `hCom2ExecCutSource`, real-side `ExecCap`, and any `Witness`
-- from `hCom2Source` into `hCom2BitOTExecCutTarget` reject it.
private example (cap : ℕ → ℕ) (C : Finset (Fin 2)) :
    let A := hcom2DoublingAdv
    let S := compSim hCom2Sim A
    (hCom2Source (List Bool) (List Bool)).Tests hcomPartyPort bitsPort A C hcom2FeedbackEnv ∧
    (hCom2Target (List Bool) (List Bool)).Tests hcomPartyPort bitsPort S C hcom2FeedbackEnv ∧
    Computational.Witness hcomPartyPort bitsPort (hCom2Source (List Bool) (List Bool))
      (hCom2Target (List Bool) (List Bool))
      (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol A S ∧
    ¬ Computational.ExecCap hcomPartyPort hCom2CompNetPort bitsPort
      (hCom2WordProtocol cap) A C hcom2FeedbackEnv ∧
    ¬ (hCom2BitOTExecCutTarget cap bitsPort).Tests hcomPartyPort bitsPort S C hcom2FeedbackEnv ∧
    ¬ (hCom2ExecCutSource bitsPort).Tests hcomPartyPort bitsPort A C hcom2FeedbackEnv ∧
    ¬ Computational.Witness hcomPartyPort bitsPort (hCom2Source (List Bool) (List Bool))
      (hCom2BitOTExecCutTarget cap bitsPort)
      (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol A S := by
  intro A S
  have hA := hcom2DoublingAdv_eligible
  have hnoS : ¬ Computational.AdversaryCap hcomPartyPort hCom2IdealNetPort bitsPort S C
      hcom2FeedbackEnv :=
    not_adversaryCap_hcom2FeedbackEnv C fun _ _ _ => by
      simp only [S, A, compSim, Machine.comp, hcom2DoublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl
  have hnoA : ¬ Computational.AdversaryCap hcomPartyPort hCom2RealNetPort bitsPort A C
      hcom2FeedbackEnv :=
    not_adversaryCap_hcom2FeedbackEnv C fun _ _ _ => rfl
  have hnoT : ¬ (hCom2BitOTExecCutTarget cap bitsPort).Tests hcomPartyPort bitsPort S C
      hcom2FeedbackEnv := fun h => hnoS h.2.1
  have hw := hCom2Word_execCut_witness cap bitsPort hA
  exact ⟨⟨hcom2FeedbackEnv_isPPT, trivial⟩, ⟨hcom2FeedbackEnv_isPPT, trivial⟩,
    hCom2_witness cap bitsPort ⟨hA.1, trivial⟩, fun h => hnoA h.1, hnoT,
    fun h => hnoT (hw.carry C hcom2FeedbackEnv h),
    fun w => hnoT (w.carry C hcom2FeedbackEnv ⟨hcom2FeedbackEnv_isPPT, trivial⟩)⟩

-- Concrete `RuntimeBudget` `#10521` separation and positive pairing of `hcom2DoublingAdv` with
-- `hcom2ScaleEnv bitsCtrlQ` (including closed `IsPPT encBool` output laws at `cap κ = 2 ^ κ`).
private example (cap : ℕ → ℕ) (C : Finset (Fin 2)) :
    let A := hcom2DoublingAdv
    let S := compSim hCom2Sim A
    let draw : Computational.Sampler := fun _ => pure []
    let Zok := hcom2ScaleEnv (R := List Bool) bitsCtrlQ
    let expCap : ℕ → ℕ := fun κ => 2 ^ κ
    (∃ b, (hCom2RuntimeSource bitsPort).tester 0 b A C hcom2FeedbackEnv draw ∧
      (hCom2RuntimeTarget bitsPort).tester 0 b S C hcom2FeedbackEnv draw) ∧
    (∀ κ b d, ¬ (hCom2ExecCutRuntimeTarget cap bitsPort).tester κ b S C hcom2FeedbackEnv d ∧
      ¬ (hCom2ExecCutRuntimeSource bitsPort).tester κ b A C hcom2FeedbackEnv d) ∧
    (∀ Φ ε, ¬ Computational.ConcreteWitness (hCom2RuntimeSource bitsPort)
      (hCom2ExecCutRuntimeTarget cap bitsPort)
      (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol A S Φ ε) ∧
    (hCom2BitOTExecCutTarget cap bitsPort).Tests hcomPartyPort bitsPort S C Zok ∧
    IsPPT encBool (fun κ z => exec (fHCom2Word expCap).toProtocol S C Zok κ z) ∧
    IsPPT encBool (fun κ z => exec (hCom2WordProtocol expCap) A C Zok κ z) := by
  intro A S draw Zok expCap
  have hA := hcom2DoublingAdv_eligible
  have hnoS : ¬ Computational.AdversaryCap hcomPartyPort hCom2IdealNetPort bitsPort S C
      hcom2FeedbackEnv :=
    not_adversaryCap_hcom2FeedbackEnv C fun _ _ _ => by
      simp only [S, A, compSim, Machine.comp, hcom2DoublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl
  have hw := hCom2Word_execCut_witness cap bitsPort hA
  have hdraw : IsPPTOn encUnary encBits draw := (ComputableInPolyTime.const []).isPPTOn
  obtain ⟨budget, _, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hcom2FeedbackEnv_isPPT hdraw (fun _ => 0) (.const 0)
  have hZokP := hcom2ScaleEnv_isPPT bitsPort bitsCtrlQ computable_bitsCtrlQ
  have hZokC := hcom2ScaleEnv_cost bitsPort bitsCtrlQ computable_bitsCtrlQ
  exact ⟨⟨budget 0, ⟨trivial, Nat.zero_le _, hrun 0⟩, ⟨trivial, Nat.zero_le _, hrun 0⟩⟩,
    fun _ _ _ => ⟨fun h => hnoS h.1.1,
      fun h => hnoS (hw.carry C hcom2FeedbackEnv ⟨hcom2FeedbackEnv_isPPT, h.1⟩).2.1⟩,
    fun _ _ w => hnoS (w.carry 0 (budget 0) C hcom2FeedbackEnv draw
      ⟨trivial, Nat.zero_le _, hrun 0⟩).1.1,
    hw.carry C Zok ⟨hZokP, hZokC⟩,
    isPPT_ideal_exec_fHCom2Word_compSim_of_cost computable_two_pow hCom2Sim_isPPT
      steadyAdversaryAdmissible_hCom2Sim.requestCostBounded hA.1 hA.2 C hZokP hZokC,
    isPPT_real_exec_hCom2Hybrid_composeFamily_of_cost
      (fun j => (fHComWord_isPPT j computable_two_pow).toProtocol) hA.1 hA.2 C hZokP hZokC⟩

/-! #### Broken-endpoint refutation (non-vacuity of `hCom2ExecCutSource`) -/

private def alwaysAbortHCom2Proto :
    Protocol 2 HComInput HComOutput HCom2CompQ HCom2CompR := fun _ _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl _ => fun s => pure (some .aborted, s)
      | .inr _ => fun s => pure (.inr (.inl none), s) }

private def pollCommitOnceEnv : Environment 2 HComInput HComOutput HCom2RealQ HCom2RealR :=
  fun _ _ => do
    let r ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl ((1 : Fin 2), .queryCommit 0))
    pure r.isSome

private theorem pollCommitOnceEnv_tests (C : Finset (Fin 2)) :
    (hCom2ExecCutSource hCom2RealNetPort).Tests hcomPartyPort hCom2RealNetPort
      (dummyAdversary 2 _ _) C pollCommitOnceEnv := by
  let iE := WordInterface.exec hcomPartyPort hCom2RealNetPort
  let q₀ : Fin 2 × HComInput := ((1 : Fin 2), .queryCommit 0)
  refine ⟨?_, ⟨fun _ => (hcomPartyPort.query q₀).length + 1, .const _, fun _ _ =>
    ((OracleComp.IsCostBounded.query (cost := iE.requestCost)
      (Sum.inr (Sum.inl q₀))).bind fun _ => .pure _ 0).mono (Nat.add_zero _).le⟩⟩
  have _ := hcomPartyPort.replyDecoder.computableInPolyTime
  have hout : ComputableInPolyTime
      (fun p : EnvParam × List Bool => (hcomPartyPort.replyDecoder.decode p.2).isSome)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hq := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (ComputableInPolyTime.const (encIn := encEnvParam) (hcomPartyPort.query q₀)) hlim
  have hstep : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBool fun e =>
      (List.take e.replyBound <$> ProbOracleComp.query
        (spec := fun _ : iE.Channel × List Bool => List Bool)
        (.inl (), hcomPartyPort.query q₀)) >>= fun w =>
        pure (hcomPartyPort.replyDecoder.decode w).isSome :=
    hq.bind_with hout.isOraclePPTOn
  exact hstep.congr fun _ _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      simp only [pollCommitOnceEnv, q₀, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, WordInterface.exec,
        WordInterface.sum, WordInterface.net, Sum.map_inl, Sum.elim_inl]
      rfl)

private theorem advantage_alwaysAbortHCom2_eq_one (cap : ℕ → ℕ)
    (S : ExecAdversary 2 HComInput HComOutput HCom2Backdoor (Option HComOutput)
      HCom2RealQ HCom2RealR) (κ : ℕ) :
    Game.advantage
      (Computational.sampled
        (exec alwaysAbortHCom2Proto (dummyAdversary 2 _ _) ∅ pollCommitOnceEnv)
        (fun _ => pure []) κ)
      (Computational.sampled
        (exec (fHCom2Word cap).toProtocol S ∅ pollCommitOnceEnv)
        (fun _ => pure []) κ) = 1 := by
  have hreal : (exec alwaysAbortHCom2Proto (dummyAdversary 2 _ _) ∅ pollCommitOnceEnv κ []).eval =
      PMF.pure true := by
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    have hstep (s : (corruptRouter ∅ (alwaysAbortHCom2Proto κ ∅)).State) :
        (corruptRouter ∅ (alwaysAbortHCom2Proto κ ∅)).runFrom (pollCommitOnceEnv κ []) s =
          pure (true, s) := by
      dsimp only [pollCommitOnceEnv]
      rw [Machine.runFrom_bind, Machine.runFrom_query,
        corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty _)]
      exact (pure_bind (some HComOutput.aborted, s) _).trans (Machine.runFrom_pure _ true s)
    simp only [hstep, Machine.closeEval_pure, PMF.pure_map, PMF.bind_const]
  have hideal : (exec (fHCom2Word cap).toProtocol S ∅ pollCommitOnceEnv κ []).eval =
      PMF.pure false := by
    have hstep : ((HCom2WordState.init (cap κ)).stepInput 1 (.queryCommit 0)).1 = none := by
      simp [HCom2WordState.stepInput, HCom2WordState.bank, HCom2WordState.init,
        HComWordState.stepReceiver, HComWordState.init]
    simp only [exec, Machine.run, Machine.link, pollCommitOnceEnv, execMachine, Machine.comp,
      liftAdversary, Machine.liftRight, IdealFunctionality.toProtocol, fHCom2Word, corruptRouter,
      Finset.notMem_empty, ↓dreduceIte, StateT.run, StateT.lift, ProbOracleComp.sample_pure,
      bind_pure_comp, map_pure, Machine.runFrom_query, Machine.runFrom_map,
      Machine.closeProgram_map, Machine.closeProgram_sample, pure_bind, ProbComp.eval_map]
    rw [PMF.map_comp]
    change PMF.map (fun _ => ((HCom2WordState.init (cap κ)).stepInput 1 (.queryCommit 0)).1.isSome)
      (S κ ∅).init.eval = PMF.pure false
    rw [hstep, Option.isSome_none]
    exact PMF.map_const _ false
  simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind, hreal, hideal,
    Game.advantage_pure_false, Game.succProbability, PMF.pure_apply, ↓reduceIte,
    ENNReal.toNNReal_one]

-- `alwaysAbortHCom2Proto` fails both asymptotic `EmulatesOn` and `RuntimeBudget`-indexed
-- `ConcreteEmulates` (for every error strictly below `1` at `κ = 0`) against `fHCom2Word cap`.
private example (cap : ℕ → ℕ) :
    ¬ Computational.EmulatesOn hcomPartyPort hCom2RealNetPort
        (hCom2ExecCutSource hCom2RealNetPort) (hCom2BitOTExecCutTarget cap hCom2RealNetPort)
        alwaysAbortHCom2Proto (fHCom2Word cap).toProtocol ∧
    ∀ Φ ε, (∀ b, ε 0 b < 1) →
      ¬ Computational.ConcreteEmulates (hCom2ExecCutRuntimeSource hCom2RealNetPort)
          (hCom2ExecCutRuntimeTarget cap hCom2RealNetPort)
          alwaysAbortHCom2Proto (fHCom2Word cap).toProtocol Φ ε := by
  have hD : (hCom2ExecCutSource hCom2RealNetPort).Eligible hCom2RealNetPort
      (dummyAdversary 2 _ _) :=
    ⟨Adversary.isPPT_dummyAdversary 2 _, adversaryRequestCostBounded_dummyAdversary 2 _⟩
  have hZ := pollCommitOnceEnv_tests ∅
  have hdraw : IsPPTOn encUnary encBits (fun _ : ℕ => pure ([] : List Bool)) :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  refine ⟨fun hem => ?_, fun Φ ε hε hcem => ?_⟩
  · obtain ⟨S, w⟩ := hem (dummyAdversary 2 _ _) hD
    have hneg := w.close ∅ pollCommitOnceEnv hZ (fun _ => pure []) hdraw
    simp only [advantage_alwaysAbortHCom2_eq_one] at hneg
    exact not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) hneg
  · obtain ⟨S, w⟩ := hcem (dummyAdversary 2 _ _) hD
    obtain ⟨budget, _, _, hrun⟩ :=
      Computational.exists_polyRuntimeSchedule hZ.1 hdraw (fun _ => 0) (.const 0)
    have hle := w.bound 0 (budget 0) ∅ pollCommitOnceEnv (fun _ => pure [])
      ⟨hZ.2, Nat.zero_le _, hrun 0⟩
    rw [advantage_alwaysAbortHCom2_eq_one] at hle
    exact not_lt_of_ge hle (hε (budget 0))

end CslibFrontierTests.Crypto.UCDummyAdversary.HCom2WordExecCutTests
